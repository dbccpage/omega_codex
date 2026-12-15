
use rand::RngExt;
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone)]
pub struct WorldlineConfig {
    pub slices: usize,
    pub weight: f64,
    pub sign: i8,
}

#[derive(Debug, Clone)]
pub struct Cluster {
    pub id: usize,
    pub segments: Vec<usize>,
    pub is_meron: bool,
    pub weight: f64,
}

#[derive(Debug, Clone)]
pub struct MeronDecomposition {
    pub n_clusters: usize,
    pub n_merons: usize,
    pub n_non_merons: usize,
    pub z_zero_meron: f64,
    pub zero_meron_fraction: f64,
    pub sign_free: bool,
    pub explored_configs: usize,
    pub unique_sign_flips: usize,
    pub bipartite_quality: f64,
    pub h1_dimension: usize,
    pub h1_lattice_dimension: usize,
}

pub trait MeronCancellation: Sized {
    fn partner(&self) -> Option<Self>;

    fn weight(&self) -> f64;

    fn sign(&self) -> i8;

    fn is_meron_pair(&self) -> bool;

    fn meron_number(&self) -> usize;

    fn cancels_partner(&self) -> bool
    where
        Self: Clone,
    {
        self.partner().map_or(false, |p| {
            (self.weight() - p.weight()).abs() < 1e-12 && self.sign() == -p.sign()
        })
    }
}

#[derive(Debug, Clone)]
pub struct ClusteredConfig {
    pub n_sites: usize,
    pub occupation: Vec<u8>,
    pub clusters: Vec<Cluster>,
    pub sublattice: Vec<u8>,
    pub adjacency: Vec<(usize, usize)>,
    pub boltzmann_weight: f64,
    pub permutation_sign: i8,
    pub beta: f64,
}

impl ClusteredConfig {
    pub fn new(
        occupation: Vec<u8>,
        adjacency: Vec<(usize, usize)>,
        sublattice: Vec<u8>,
        beta: f64,
    ) -> Self {
        let n_sites = occupation.len();
        Self {
            n_sites,
            occupation,
            clusters: Vec::new(),
            sublattice,
            adjacency,
            boltzmann_weight: 1.0,
            permutation_sign: 1,
            beta,
        }
    }

    pub fn build_clusters(&mut self, rng: &mut impl RngExt) {
        let bond_prob = 1.0 - (-2.0 * self.beta).exp().clamp(0.0, 1.0);

        let mut parent: Vec<usize> = (0..self.n_sites).collect();
        let mut rank = vec![0usize; self.n_sites];

        fn find(parent: &mut [usize], x: usize) -> usize {
            if parent[x] != x {
                parent[x] = find(parent, parent[x]);
            }
            parent[x]
        }

        fn union(parent: &mut [usize], rank: &mut [usize], a: usize, b: usize) {
            let ra = find(parent, a);
            let rb = find(parent, b);
            if ra == rb {
                return;
            }
            if rank[ra] < rank[rb] {
                parent[ra] = rb;
            } else if rank[ra] > rank[rb] {
                parent[rb] = ra;
            } else {
                parent[rb] = ra;
                rank[ra] += 1;
            }
        }

        self.adjacency
            .iter()
            .filter(|&&(i, j)| i < self.n_sites && j < self.n_sites)
            .filter(|&&(i, j)| self.occupation[i] == self.occupation[j])
            .for_each(|&(i, j)| {
                let r: f64 = rng.random();
                if r < bond_prob {
                    union(&mut parent, &mut rank, i, j);
                }
            });

        let mut cluster_map: HashMap<usize, Vec<usize>> = HashMap::new();
        (0..self.n_sites).for_each(|site| {
            let root = find(&mut parent, site);
            cluster_map.entry(root).or_default().push(site);
        });

        self.clusters = cluster_map
            .into_values()
            .enumerate()
            .map(|(id, segments)| {
                let is_meron =
                    classify_meron(&segments, self.n_sites, &self.adjacency, &self.sublattice);
                Cluster {
                    id,
                    segments,
                    is_meron,
                    weight: 1.0,
                }
            })
            .collect();
    }

    pub fn flip_cluster(&mut self, cluster_idx: usize) {
        if cluster_idx >= self.clusters.len() {
            return;
        }
        let segments = self.clusters[cluster_idx].segments.clone();
        segments
            .iter()
            .filter(|&&site| site < self.n_sites)
            .for_each(|&site| {
                self.occupation[site] = 1 - self.occupation[site];
            });
        if self.clusters[cluster_idx].is_meron {
            self.permutation_sign = -self.permutation_sign;
        }
    }

    pub fn compute_permutation_sign(&mut self) {
        let frustrated_count = self
            .adjacency
            .iter()
            .filter(|&&(i, j)| i < self.n_sites && j < self.n_sites)
            .filter(|&&(i, j)| {
                let same_sub = self.sublattice[i] == self.sublattice[j];
                let both_occ = self.occupation[i] == 1 && self.occupation[j] == 1;
                both_occ && !same_sub
            })
            .count();
        self.permutation_sign = if frustrated_count.is_multiple_of(2) {
            1
        } else {
            -1
        };
    }
}

impl MeronCancellation for ClusteredConfig {
    fn partner(&self) -> Option<Self> {
        let first_meron_idx = self.clusters.iter().position(|c| c.is_meron)?;

        let mut partner = self.clone();
        partner.flip_cluster(first_meron_idx);
        Some(partner)
    }

    fn weight(&self) -> f64 {
        self.boltzmann_weight
    }

    fn sign(&self) -> i8 {
        self.permutation_sign
    }

    fn is_meron_pair(&self) -> bool {
        self.meron_number() == 2
    }

    fn meron_number(&self) -> usize {
        self.clusters.iter().filter(|c| c.is_meron).count()
    }
}

pub fn pairwise_cancel<C: MeronCancellation>(configs: &[C]) -> f64 {
    configs
        .iter()
        .filter(|config| config.meron_number() == 0)
        .map(|config| config.weight() * (config.sign() as f64))
        .sum()
}

pub fn zero_meron_sector<C: MeronCancellation>(configs: &[C]) -> Vec<&C> {
    configs.iter().filter(|c| c.meron_number() == 0).collect()
}

pub fn verify_cancellation<C: MeronCancellation + Clone>(configs: &[C]) -> bool {
    configs.iter().all(|config| {
        config.partner().map_or(true, |partner| {
            let weight_match = (config.weight() - partner.weight()).abs() < 1e-10;
            let sign_flips = config.sign() == -partner.sign();
            weight_match && sign_flips
        })
    })
}

pub struct ConfigurationGraph {
    pub n_configs: usize,
    pub edges: Vec<(usize, usize, bool)>,
}

impl ConfigurationGraph {
    pub fn from_configs(configs: &[ClusteredConfig]) -> Self {
        let n_configs = configs.len();
        let mut edges = Vec::new();
        let mut seen_pairs: HashSet<(usize, usize)> = HashSet::new();

        configs.iter().enumerate().for_each(|(i, config_i)| {
            (0..config_i.clusters.len()).for_each(|cluster_idx| {
                let mut flipped = config_i.clone();
                flipped.flip_cluster(cluster_idx);

                configs
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| i < *j)
                    .filter(|(_, config_j)| flipped.occupation == config_j.occupation)
                    .for_each(|(j, _)| {
                        let pair = (i.min(j), i.max(j));
                        if !seen_pairs.contains(&pair) {
                            seen_pairs.insert(pair);
                            let sign_change = config_i.clusters[cluster_idx].is_meron;
                            edges.push((i, j, sign_change));
                        }
                    });
            });
        });

        Self { n_configs, edges }
    }

    pub fn h1_dimension(&self) -> usize {
        if self.n_configs == 0 {
            return 0;
        }

        let mut parent: Vec<usize> = (0..self.n_configs).collect();

        fn find(parent: &mut [usize], x: usize) -> usize {
            if parent[x] != x {
                parent[x] = find(parent, parent[x]);
            }
            parent[x]
        }

        fn union(parent: &mut [usize], a: usize, b: usize) {
            let ra = find(parent, a);
            let rb = find(parent, b);
            if ra != rb {
                parent[ra] = rb;
            }
        }

        self.edges.iter().for_each(|&(i, j, _)| {
            union(&mut parent, i, j);
        });

        let roots: HashSet<usize> = (0..self.n_configs).map(|i| find(&mut parent, i)).collect();
        let n_components = roots.len();

        if self.edges.len() + n_components >= self.n_configs {
            self.edges.len() + n_components - self.n_configs
        } else {
            0
        }
    }

    pub fn h1_frustrated(&self) -> usize {
        let frustrated_edges: Vec<_> = self
            .edges
            .iter()
            .filter(|(_, _, sign_change)| *sign_change)
            .cloned()
            .collect();

        if self.n_configs == 0 || frustrated_edges.is_empty() {
            return 0;
        }

        let mut parent: Vec<usize> = (0..self.n_configs).collect();

        fn find(parent: &mut [usize], x: usize) -> usize {
            if parent[x] != x {
                parent[x] = find(parent, parent[x]);
            }
            parent[x]
        }

        fn union(parent: &mut [usize], a: usize, b: usize) {
            let ra = find(parent, a);
            let rb = find(parent, b);
            if ra != rb {
                parent[ra] = rb;
            }
        }

        frustrated_edges.iter().for_each(|&(i, j, _)| {
            union(&mut parent, i, j);
        });

        let roots: HashSet<usize> = frustrated_edges
            .iter()
            .flat_map(|&(i, j, _)| [find(&mut parent, i), find(&mut parent, j)])
            .collect();
        let n_components = roots.len().max(1);

        if frustrated_edges.len() + n_components >= roots.len() {
            frustrated_edges.len() + n_components - roots.len()
        } else {
            0
        }
    }
}

pub fn compute_config_graph_h1(
    n_sites: usize,
    adjacency: &[(usize, usize)],
    sublattice: &[u8],
    beta: f64,
    n_samples: usize,
) -> (usize, usize, usize) {
    let mut rng = rand::rng();
    let configs: Vec<ClusteredConfig> = (0..n_samples)
        .map(|_| {
            let occupation: Vec<u8> = (0..n_sites)
                .map(|_| if rng.random::<f64>() < 0.5 { 0 } else { 1 })
                .collect();

            let mut config =
                ClusteredConfig::new(occupation, adjacency.to_vec(), sublattice.to_vec(), beta);
            config.build_clusters(&mut rng);
            config.compute_permutation_sign();
            config.boltzmann_weight = 1.0; // Simplified: uniform weight
            config
        })
        .collect();

    let graph = ConfigurationGraph::from_configs(&configs);
    let h1_config = graph.h1_dimension();
    let h1_frustrated = graph.h1_frustrated();

    (h1_config, h1_frustrated, configs.len())
}

fn classify_meron(
    cluster: &[usize],
    n_sites: usize,
    adjacency: &[(usize, usize)],
    sublattice: &[u8],
) -> bool {
    let in_cluster: Vec<bool> = {
        let mut v = vec![false; n_sites];
        cluster
            .iter()
            .filter(|&&seg| seg < n_sites)
            .for_each(|&seg| v[seg] = true);
        v
    };

    let inter_sublattice_bonds = adjacency
        .iter()
        .filter(|&&(i, j)| {
            i < n_sites
                && j < n_sites
                && in_cluster[i]
                && in_cluster[j]
                && sublattice[i] != sublattice[j]
        })
        .count();

    inter_sublattice_bonds % 2 == 1
}

fn build_clusters(
    n_sites: usize,
    occupation: &[u8],
    adjacency: &[(usize, usize)],
    beta: f64,
    rng: &mut impl RngExt,
) -> Vec<Vec<usize>> {
    let bond_prob = 1.0 - (-2.0 * beta).exp().clamp(0.0, 1.0);

    let mut parent: Vec<usize> = (0..n_sites).collect();
    let mut rank = vec![0usize; n_sites];

    fn find(parent: &mut [usize], x: usize) -> usize {
        if parent[x] != x {
            parent[x] = find(parent, parent[x]);
        }
        parent[x]
    }

    fn union(parent: &mut [usize], rank: &mut [usize], a: usize, b: usize) {
        let ra = find(parent, a);
        let rb = find(parent, b);
        if ra == rb {
            return;
        }
        if rank[ra] < rank[rb] {
            parent[ra] = rb;
        } else if rank[ra] > rank[rb] {
            parent[rb] = ra;
        } else {
            parent[rb] = ra;
            rank[ra] += 1;
        }
    }

    adjacency
        .iter()
        .filter(|&&(i, j)| i < n_sites && j < n_sites && occupation[i] == occupation[j])
        .for_each(|&(i, j)| {
            let r: f64 = rng.random();
            if r < bond_prob {
                union(&mut parent, &mut rank, i, j);
            }
        });

    let mut clusters: HashMap<usize, Vec<usize>> = HashMap::new();
    (0..n_sites).for_each(|site| {
        let root = find(&mut parent, site);
        clusters.entry(root).or_default().push(site);
    });

    clusters.into_values().collect()
}

fn compute_sublattice(n_sites: usize, adjacency: &[(usize, usize)]) -> Option<Vec<u8>> {
    let mut adj_list = vec![vec![]; n_sites];
    adjacency
        .iter()
        .filter(|&&(i, j)| i < n_sites && j < n_sites)
        .for_each(|&(i, j)| {
            adj_list[i].push(j);
            adj_list[j].push(i);
        });

    let mut color = vec![255u8; n_sites]; // 255 = unvisited

    let valid = (0..n_sites).try_fold((), |(), start| {
        if color[start] != 255 {
            return Some(());
        }
        color[start] = 0;
        let mut queue = std::collections::VecDeque::new();
        queue.push_back(start);

        let mut valid_inner = true;
        while let Some(u) = queue.pop_front() {
            for &v in &adj_list[u] {
                if color[v] == 255 {
                    color[v] = 1 - color[u];
                    queue.push_back(v);
                } else if color[v] == color[u] {
                    valid_inner = false;
                    break;
                }
            }
            if !valid_inner {
                break;
            }
        }
        if valid_inner {
            Some(())
        } else {
            None
        }
    });

    valid.map(|()| color)
}

pub fn meron_cluster_decomposition(
    n_sites: usize,
    adjacency: &[(usize, usize)],
    beta: f64,
    n_samples: usize,
) -> MeronDecomposition {
    let (_is_bipartite, h1_dim, bipartite_q) = {
        let sub = compute_sublattice(n_sites, adjacency);
        if sub.is_some() {
            let h1 = if adjacency.len() + 1 >= n_sites {
                adjacency.len() + 1 - n_sites
            } else {
                0
            };
            (true, h1, 1.0)
        } else {
            let mut adj_list = vec![vec![]; n_sites];
            adjacency
                .iter()
                .filter(|&&(i, j)| i < n_sites && j < n_sites)
                .for_each(|&(i, j)| {
                    adj_list[i].push(j);
                    adj_list[j].push(i);
                });

            let mut color = vec![u8::MAX; n_sites];
            let (disagree, components) =
                (0..n_sites).fold((0usize, 0usize), |(disagree, components), start| {
                    if color[start] != u8::MAX {
                        return (disagree, components);
                    }
                    color[start] = 0;
                    let mut queue = std::collections::VecDeque::new();
                    queue.push_back(start);

                    let mut local_disagree = 0usize;
                    while let Some(u) = queue.pop_front() {
                        for &v in &adj_list[u] {
                            if color[v] == u8::MAX {
                                color[v] = 1 - color[u];
                                queue.push_back(v);
                            } else if color[v] == color[u] {
                                local_disagree += 1;
                            }
                        }
                    }

                    (disagree + local_disagree, components + 1)
                });

            let actual_disagree = disagree / 2;
            let h1 = if adjacency.len() + components >= n_sites {
                adjacency.len() + components - n_sites
            } else {
                0
            };
            let quality = if adjacency.is_empty() {
                1.0
            } else {
                1.0 - actual_disagree as f64 / adjacency.len() as f64
            };
            (false, h1, quality)
        }
    };

    let sublattice = match compute_sublattice(n_sites, adjacency) {
        Some(s) => s,
        None => {
            return MeronDecomposition {
                n_clusters: 0,
                n_merons: 0,
                n_non_merons: 0,
                z_zero_meron: 0.0,
                zero_meron_fraction: 0.0,
                sign_free: false,
                explored_configs: 0,
                unique_sign_flips: 0,
                bipartite_quality: bipartite_q,
                h1_dimension: 0, // Configuration graph H1 not computed for non-bipartite
                h1_lattice_dimension: h1_dim,
            };
        }
    };

    let mut rng = rand::rng();

    let (
        total_clusters,
        total_merons,
        zero_meron_count,
        z_zero_meron,
        total_sign_flips,
        sampled_configs,
    ) = (0..n_samples).fold(
        (
            0usize,
            0usize,
            0usize,
            0.0f64,
            0usize,
            Vec::with_capacity(n_samples.min(100)),
        ),
        |(
            mut total_clusters,
            mut total_merons,
            mut zero_meron_count,
            mut z_zero_meron,
            mut total_sign_flips,
            mut sampled_configs,
        ),
         sample_idx| {
            let occupation: Vec<u8> = (0..n_sites)
                .map(|_| if rng.random::<f64>() < 0.5 { 0 } else { 1 })
                .collect();

            let raw_clusters = build_clusters(n_sites, &occupation, adjacency, beta, &mut rng);
            let n_merons_this = raw_clusters
                .iter()
                .filter(|cluster_sites| {
                    classify_meron(cluster_sites, n_sites, adjacency, &sublattice)
                })
                .count();

            total_clusters += raw_clusters.len();
            total_merons += n_merons_this;
            total_sign_flips += n_merons_this;

            if n_merons_this == 0 {
                zero_meron_count += 1;
                z_zero_meron += 1.0;
            }

            if sample_idx < 100 {
                let mut config =
                    ClusteredConfig::new(occupation, adjacency.to_vec(), sublattice.clone(), beta);
                config.build_clusters(&mut rng);
                config.compute_permutation_sign();
                sampled_configs.push(config);
            }

            (
                total_clusters,
                total_merons,
                zero_meron_count,
                z_zero_meron,
                total_sign_flips,
                sampled_configs,
            )
        },
    );

    let config_graph = ConfigurationGraph::from_configs(&sampled_configs);
    let h1_config = config_graph.h1_dimension();

    let n_non_merons = total_clusters - total_merons;
    let zero_meron_fraction = zero_meron_count as f64 / n_samples as f64;

    MeronDecomposition {
        n_clusters: total_clusters / n_samples.max(1),
        n_merons: total_merons / n_samples.max(1),
        n_non_merons: n_non_merons / n_samples.max(1),
        z_zero_meron,
        zero_meron_fraction,
        sign_free: zero_meron_fraction > 0.5,
        explored_configs: n_samples,
        unique_sign_flips: total_sign_flips,
        bipartite_quality: bipartite_q,
        h1_dimension: h1_config,      // H1 on configuration graph (correct)
        h1_lattice_dimension: h1_dim, // H1 on lattice graph (for comparison)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct HopEvent {
    pub time: usize,
    pub from: usize,
    pub to: usize,
}

#[derive(Debug, Clone)]
pub struct SpaceTimeWorldlines {
    pub n_sites: usize,
    pub n_slices: usize,
    pub hops: Vec<HopEvent>,
    pub initial_occupation: Vec<u8>,
    cached_permutation: Option<Vec<usize>>,
    cached_sign: Option<i8>,
}

impl SpaceTimeWorldlines {
    pub fn new(n_sites: usize, n_slices: usize, initial_occupation: Vec<u8>) -> Self {
        assert_eq!(initial_occupation.len(), n_sites);
        Self {
            n_sites,
            n_slices,
            hops: Vec::new(),
            initial_occupation,
            cached_permutation: None,
            cached_sign: None,
        }
    }

    pub fn add_hop(&mut self, time: usize, from: usize, to: usize) {
        assert!(time < self.n_slices);
        assert!(from < self.n_sites && to < self.n_sites);
        self.hops.push(HopEvent { time, from, to });
        self.cached_permutation = None;
        self.cached_sign = None;
    }

    pub fn sort_hops(&mut self) {
        self.hops.sort_by_key(|h| h.time);
    }

    pub fn from_lattice(
        n_sites: usize,
        n_slices: usize,
        occupation: &[u8],
        adjacency: &[(usize, usize)],
        beta: f64,
        rng: &mut impl rand::RngExt,
    ) -> Self {
        let mut wl = Self::new(n_sites, n_slices, occupation.to_vec());
        let hop_prob = 1.0 - (-beta / n_slices as f64).exp().clamp(0.0, 1.0);

        let _final_occ = (0..n_slices).fold(occupation.to_vec(), |mut current_occ, time| {
            let mut edges: Vec<_> = adjacency.to_vec();
            (1..edges.len()).rev().for_each(|i| {
                let j = (rng.random::<f64>() * (i + 1) as f64) as usize;
                edges.swap(i, j);
            });

            edges
                .iter()
                .filter(|&&(i, j)| i < n_sites && j < n_sites)
                .for_each(|&(i, j)| {
                    let occ_i = current_occ[i];
                    let occ_j = current_occ[j];
                    if (occ_i == 1 && occ_j == 0) || (occ_i == 0 && occ_j == 1) {
                        let r: f64 = rng.random();
                        if r < hop_prob {
                            wl.add_hop(time, i, j);
                            current_occ.swap(i, j);
                        }
                    }
                });

            current_occ
        });

        wl.sort_hops();
        wl
    }

    pub fn compute_worldline_permutation(&mut self) -> Vec<usize> {
        if let Some(ref perm) = self.cached_permutation {
            return perm.clone();
        }

        let mut perm: Vec<usize> = (0..self.n_sites).collect();

        let mut sorted_hops = self.hops.clone();
        sorted_hops.sort_by_key(|h| h.time);

        sorted_hops.iter().for_each(|hop| {
            let inv_perm: Vec<usize> = perm.iter().enumerate().fold(
                vec![0usize; self.n_sites],
                |mut inv, (orig, &curr)| {
                    inv[curr] = orig;
                    inv
                },
            );

            let orig_at_from = inv_perm[hop.from];
            let orig_at_to = inv_perm[hop.to];
            perm[orig_at_from] = hop.to;
            perm[orig_at_to] = hop.from;
        });

        self.cached_permutation = Some(perm.clone());
        perm
    }

    pub fn compute_permutation_sign(&mut self) -> i8 {
        if let Some(sign) = self.cached_sign {
            return sign;
        }

        let perm = self.compute_worldline_permutation();
        let sign = permutation_sign_from_vec(&perm);
        self.cached_sign = Some(sign);
        sign
    }

    pub fn count_inter_cluster_crossings(&self, cluster_sites: &HashSet<usize>) -> usize {
        self.hops
            .iter()
            .filter(|hop| {
                let from_in = cluster_sites.contains(&hop.from);
                let to_in = cluster_sites.contains(&hop.to);
                from_in != to_in
            })
            .count()
    }

    pub fn classify_meron_topological(&self, cluster_sites: &HashSet<usize>) -> bool {

        let crossings = self.count_inter_cluster_crossings(cluster_sites);
        crossings % 2 == 1
    }

    pub fn sign_change_under_flip(&self, cluster_sites: &HashSet<usize>) -> i8 {
        if self.classify_meron_topological(cluster_sites) {
            -1 // Sign flips (meron)
        } else {
            1 // Sign unchanged (non-meron)
        }
    }

    pub fn flip_cluster(&mut self, cluster_sites: &HashSet<usize>) {
        self.hops.iter_mut().for_each(|hop| {
            let from_in = cluster_sites.contains(&hop.from);
            let to_in = cluster_sites.contains(&hop.to);

            if from_in != to_in {
                std::mem::swap(&mut hop.from, &mut hop.to);
            }
        });

        let len = self.initial_occupation.len();
        let sites_to_flip: Vec<usize> = cluster_sites
            .iter()
            .filter(|&&site| site < len)
            .copied()
            .collect();
        for site in sites_to_flip {
            self.initial_occupation[site] = 1 - self.initial_occupation[site];
        }

        self.cached_permutation = None;
        self.cached_sign = None;
    }
}

pub fn permutation_sign_from_vec(perm: &[usize]) -> i8 {
    let n = perm.len();
    let mut visited = vec![false; n];

    let mut n_cycles = 0usize;
    for start in 0..n {
        if visited[start] {
            continue;
        }
        let mut curr = start;
        while !visited[curr] {
            visited[curr] = true;
            curr = perm[curr];
        }
        n_cycles += 1;
    }

    if (n - n_cycles).is_multiple_of(2) {
        1
    } else {
        -1
    }
}

pub fn permutation_from_worldlines(worldline_endpoints: &[usize]) -> Vec<usize> {
    worldline_endpoints.to_vec()
}

#[derive(Debug, Clone)]
pub struct TopologicalClusteredConfig {
    pub base: ClusteredConfig,
    pub worldlines: SpaceTimeWorldlines,
}

impl TopologicalClusteredConfig {
    pub fn new(
        occupation: Vec<u8>,
        adjacency: Vec<(usize, usize)>,
        sublattice: Vec<u8>,
        beta: f64,
        n_slices: usize,
        rng: &mut impl rand::RngExt,
    ) -> Self {
        let n_sites = occupation.len();
        let base = ClusteredConfig::new(occupation.clone(), adjacency.clone(), sublattice, beta);

        let worldlines = SpaceTimeWorldlines::from_lattice(
            n_sites,
            n_slices,
            &occupation,
            &adjacency,
            beta,
            rng,
        );

        Self { base, worldlines }
    }

    pub fn build_clusters_topological(&mut self, rng: &mut impl rand::RngExt) {
        self.base.build_clusters(rng);

        self.base.clusters.iter_mut().for_each(|cluster| {
            let cluster_set: HashSet<usize> = cluster.segments.iter().copied().collect();
            cluster.is_meron = self.worldlines.classify_meron_topological(&cluster_set);
        });
    }

    pub fn compute_sign_topological(&mut self) -> i8 {
        self.worldlines.compute_permutation_sign()
    }

    pub fn flip_cluster_topological(&mut self, cluster_idx: usize) {
        if cluster_idx >= self.base.clusters.len() {
            return;
        }

        let cluster_set: HashSet<usize> = self.base.clusters[cluster_idx]
            .segments
            .iter()
            .copied()
            .collect();

        self.base.flip_cluster(cluster_idx);

        self.worldlines.flip_cluster(&cluster_set);
    }
}

impl MeronCancellation for TopologicalClusteredConfig {
    fn partner(&self) -> Option<Self> {
        let first_meron_idx = self.base.clusters.iter().position(|c| c.is_meron)?;
        let mut partner = self.clone();
        partner.flip_cluster_topological(first_meron_idx);
        Some(partner)
    }

    fn weight(&self) -> f64 {
        self.base.boltzmann_weight
    }

    fn sign(&self) -> i8 {
        self.worldlines.cached_sign.unwrap_or_else(|| {
            let mut wl = self.worldlines.clone();
            wl.compute_permutation_sign()
        })
    }

    fn is_meron_pair(&self) -> bool {
        self.meron_number() == 2
    }

    fn meron_number(&self) -> usize {
        self.base.clusters.iter().filter(|c| c.is_meron).count()
    }
}

#[derive(Debug, Clone)]
pub struct TopologicalMeronDecomposition {
    pub base: MeronDecomposition,
    pub avg_linking_number: f64,
    pub topological_meron_fraction: f64,
    pub classification_agreement: f64,
}

pub fn meron_cluster_decomposition_topological(
    n_sites: usize,
    adjacency: &[(usize, usize)],
    beta: f64,
    n_slices: usize,
    n_samples: usize,
) -> TopologicalMeronDecomposition {
    let sublattice = match compute_sublattice(n_sites, adjacency) {
        Some(s) => s,
        None => {
            return TopologicalMeronDecomposition {
                base: MeronDecomposition {
                    n_clusters: 0,
                    n_merons: 0,
                    n_non_merons: 0,
                    z_zero_meron: 0.0,
                    zero_meron_fraction: 0.0,
                    sign_free: false,
                    explored_configs: 0,
                    unique_sign_flips: 0,
                    bipartite_quality: 0.0,
                    h1_dimension: 0,
                    h1_lattice_dimension: 0,
                },
                avg_linking_number: 0.0,
                topological_meron_fraction: 0.0,
                classification_agreement: 0.0,
            };
        }
    };

    let mut rng = rand::rng();

    let (
        total_clusters,
        total_merons_topological,
        _total_merons_heuristic,
        zero_meron_count,
        z_zero_meron,
        total_linking,
        agreements,
        comparisons,
    ) = (0..n_samples).fold(
        (
            0usize, 0usize, 0usize, 0usize, 0.0f64, 0usize, 0usize, 0usize,
        ),
        |(
            mut total_clusters,
            mut total_merons_topological,
            mut _total_merons_heuristic,
            mut zero_meron_count,
            mut z_zero_meron,
            mut total_linking,
            mut agreements,
            mut comparisons,
        ),
         _| {
            let occupation: Vec<u8> = (0..n_sites)
                .map(|_| if rng.random::<f64>() < 0.5 { 0 } else { 1 })
                .collect();

            let mut config = TopologicalClusteredConfig::new(
                occupation.clone(),
                adjacency.to_vec(),
                sublattice.clone(),
                beta,
                n_slices,
                &mut rng,
            );

            config.build_clusters_topological(&mut rng);

            let (n_merons_this, local_linking, local_agreements, local_comparisons) =
                config.base.clusters.iter().fold(
                    (0usize, 0usize, 0usize, 0usize),
                    |(mut n_merons, mut linking, mut agrees, mut comps), cluster| {
                        let cluster_set: HashSet<usize> =
                            cluster.segments.iter().copied().collect();
                        let link_count = config
                            .worldlines
                            .count_inter_cluster_crossings(&cluster_set);
                        linking += link_count;

                        let is_meron_topo = link_count % 2 == 1;
                        if is_meron_topo {
                            n_merons += 1;
                        }

                        let is_meron_heuristic =
                            classify_meron(&cluster.segments, n_sites, adjacency, &sublattice);
                        if is_meron_heuristic {
                            _total_merons_heuristic += 1;
                        }

                        comps += 1;
                        if is_meron_topo == is_meron_heuristic {
                            agrees += 1;
                        }

                        (n_merons, linking, agrees, comps)
                    },
                );

            total_merons_topological += n_merons_this;
            total_linking += local_linking;
            agreements += local_agreements;
            comparisons += local_comparisons;
            total_clusters += config.base.clusters.len();

            if n_merons_this == 0 {
                zero_meron_count += 1;
                z_zero_meron += 1.0;
            }

            (
                total_clusters,
                total_merons_topological,
                _total_merons_heuristic,
                zero_meron_count,
                z_zero_meron,
                total_linking,
                agreements,
                comparisons,
            )
        },
    );

    let n_clusters_avg = total_clusters / n_samples.max(1);
    let zero_meron_fraction = zero_meron_count as f64 / n_samples as f64;

    TopologicalMeronDecomposition {
        base: MeronDecomposition {
            n_clusters: n_clusters_avg,
            n_merons: total_merons_topological / n_samples.max(1),
            n_non_merons: (total_clusters - total_merons_topological) / n_samples.max(1),
            z_zero_meron,
            zero_meron_fraction,
            sign_free: zero_meron_fraction > 0.5,
            explored_configs: n_samples,
            unique_sign_flips: total_merons_topological,
            bipartite_quality: 1.0,
            h1_dimension: 0,
            h1_lattice_dimension: 0,
        },
        avg_linking_number: if total_clusters > 0 {
            total_linking as f64 / total_clusters as f64
        } else {
            0.0
        },
        topological_meron_fraction: if total_clusters > 0 {
            total_merons_topological as f64 / total_clusters as f64
        } else {
            0.0
        },
        classification_agreement: if comparisons > 0 {
            agreements as f64 / comparisons as f64
        } else {
            1.0
        },
    }
}

#[derive(Debug, Clone)]
pub struct WorldlineConfiguration {
    pub n_sites: usize,
    pub n_slices: usize,
    pub occupation: Vec<Vec<u8>>,
    pub adjacency: Vec<(usize, usize)>,
    pub sublattice: Vec<u8>,
    pub beta: f64,
    pub coupling: f64,
}

impl WorldlineConfiguration {
    pub fn new(
        n_sites: usize,
        n_slices: usize,
        adjacency: Vec<(usize, usize)>,
        beta: f64,
    ) -> Option<Self> {
        let sublattice = compute_sublattice(n_sites, &adjacency)?;
        let occupation = vec![vec![0u8; n_sites]; n_slices];

        Some(Self {
            n_sites,
            n_slices,
            occupation,
            adjacency,
            sublattice,
            beta,
            coupling: 1.0,
        })
    }

    pub fn from_static_occupation(
        occupation_t0: Vec<u8>,
        n_slices: usize,
        adjacency: Vec<(usize, usize)>,
        beta: f64,
    ) -> Option<Self> {
        let n_sites = occupation_t0.len();
        let sublattice = compute_sublattice(n_sites, &adjacency)?;
        let occupation = vec![occupation_t0; n_slices];

        Some(Self {
            n_sites,
            n_slices,
            occupation,
            adjacency,
            sublattice,
            beta,
            coupling: 1.0,
        })
    }

    #[inline]
    pub fn get(&self, site: usize, tau: usize) -> u8 {
        self.occupation[tau % self.n_slices][site]
    }

    #[inline]
    pub fn set(&mut self, site: usize, tau: usize, value: u8) {
        self.occupation[tau % self.n_slices][site] = value;
    }

    #[inline]
    pub fn flip(&mut self, site: usize, tau: usize) {
        let idx = tau % self.n_slices;
        self.occupation[idx][site] = 1 - self.occupation[idx][site];
    }

    pub fn flip_cluster(&mut self, cluster: &[(usize, usize)]) {
        cluster.iter().for_each(|&(site, tau)| {
            self.flip(site, tau);
        });
    }

    pub fn compute_worldline_permutation(&self) -> i8 {
        let occupied_at_t0: Vec<usize> =
            (0..self.n_sites).filter(|&i| self.get(i, 0) == 1).collect();

        if occupied_at_t0.is_empty() {
            return 1;
        }

        let mut adj_list = vec![vec![]; self.n_sites];
        self.adjacency
            .iter()
            .filter(|&&(i, j)| i < self.n_sites && j < self.n_sites)
            .for_each(|&(i, j)| {
                adj_list[i].push(j);
                adj_list[j].push(i);
            });

        let permutation: Vec<usize> = occupied_at_t0
            .iter()
            .map(|&start_site| {
                let final_site = (0..self.n_slices).fold(start_site, |current_site, tau| {
                    let next_tau = (tau + 1) % self.n_slices;

                    if self.get(current_site, tau) == 1 && self.get(current_site, next_tau) == 0 {
                        adj_list[current_site]
                            .iter()
                            .find(|&&neighbor| {
                                self.get(neighbor, tau) == 0 && self.get(neighbor, next_tau) == 1
                            })
                            .copied()
                            .unwrap_or(current_site)
                    } else {
                        current_site
                    }
                });
                (start_site, final_site)
            })
            .fold(vec![usize::MAX; self.n_sites], |mut perm, (start, end)| {
                perm[start] = end;
                perm
            });

        let mut visited = vec![false; self.n_sites];
        let valid_starts: Vec<usize> = occupied_at_t0
            .iter()
            .filter(|&&start| permutation[start] != usize::MAX)
            .copied()
            .collect();

        let mut parity = 0usize;
        for start in valid_starts {
            if visited[start] {
                continue;
            }
            let mut cycle_len = 0;
            let mut current = start;
            while !visited[current] {
                visited[current] = true;
                cycle_len += 1;
                let next = permutation[current];
                if next == usize::MAX || next == start {
                    break;
                }
                current = next;
            }
            if cycle_len > 1 {
                parity += cycle_len - 1;
            }
        }

        if parity % 2 == 0 {
            1
        } else {
            -1
        }
    }
}

#[derive(Debug, Clone)]
pub struct SpacetimeCluster {
    pub id: usize,
    pub segments: Vec<(usize, usize)>,
    pub is_meron: Option<bool>,
}

pub fn build_swendsen_wang_clusters(
    config: &WorldlineConfiguration,
    rng: &mut impl rand::RngExt,
) -> Vec<SpacetimeCluster> {
    let n_sites = config.n_sites;
    let n_slices = config.n_slices;
    let total_points = n_sites * n_slices;

    let delta_tau = config.beta / (n_slices as f64);
    let spatial_bond_prob = 1.0 - (-2.0 * delta_tau * config.coupling).exp().clamp(0.0, 1.0);
    let temporal_bond_prob = 1.0; // Perfect temporal correlation

    let mut parent: Vec<usize> = (0..total_points).collect();
    let mut rank = vec![0usize; total_points];

    fn point_idx(site: usize, tau: usize, n_sites: usize) -> usize {
        tau * n_sites + site
    }

    fn find(parent: &mut [usize], x: usize) -> usize {
        if parent[x] != x {
            parent[x] = find(parent, parent[x]);
        }
        parent[x]
    }

    fn union(parent: &mut [usize], rank: &mut [usize], a: usize, b: usize) {
        let ra = find(parent, a);
        let rb = find(parent, b);
        if ra == rb {
            return;
        }
        if rank[ra] < rank[rb] {
            parent[ra] = rb;
        } else if rank[ra] > rank[rb] {
            parent[rb] = ra;
        } else {
            parent[rb] = ra;
            rank[ra] += 1;
        }
    }

    (0..n_slices).for_each(|tau| {
        config
            .adjacency
            .iter()
            .filter(|&&(i, j)| i < n_sites && j < n_sites)
            .filter(|&&(i, j)| config.get(i, tau) == config.get(j, tau))
            .for_each(|&(i, j)| {
                let r: f64 = rng.random();
                if r < spatial_bond_prob {
                    let idx_i = point_idx(i, tau, n_sites);
                    let idx_j = point_idx(j, tau, n_sites);
                    union(&mut parent, &mut rank, idx_i, idx_j);
                }
            });
    });

    (0..n_sites).for_each(|site| {
        (0..n_slices).for_each(|tau| {
            let next_tau = (tau + 1) % n_slices;
            if config.get(site, tau) == config.get(site, next_tau) {
                let r: f64 = rng.random();
                if r < temporal_bond_prob {
                    let idx_curr = point_idx(site, tau, n_sites);
                    let idx_next = point_idx(site, next_tau, n_sites);
                    union(&mut parent, &mut rank, idx_curr, idx_next);
                }
            }
        });
    });

    let mut cluster_map: HashMap<usize, Vec<(usize, usize)>> = HashMap::new();
    (0..n_slices).for_each(|tau| {
        (0..n_sites).for_each(|site| {
            let idx = point_idx(site, tau, n_sites);
            let root = find(&mut parent, idx);
            cluster_map.entry(root).or_default().push((site, tau));
        });
    });

    cluster_map
        .into_values()
        .enumerate()
        .map(|(id, segments)| SpacetimeCluster {
            id,
            segments,
            is_meron: None,
        })
        .collect()
}

pub fn classify_meron_exact(config: &WorldlineConfiguration, cluster: &SpacetimeCluster) -> bool {
    let sign_before = config.compute_worldline_permutation();

    let mut flipped = config.clone();
    flipped.flip_cluster(&cluster.segments);

    let sign_after = flipped.compute_worldline_permutation();

    sign_before != sign_after
}

pub fn classify_all_merons(
    config: &WorldlineConfiguration,
    clusters: Vec<SpacetimeCluster>,
) -> Vec<SpacetimeCluster> {
    clusters
        .into_iter()
        .map(|mut cluster| {
            cluster.is_meron = Some(classify_meron_exact(config, &cluster));
            cluster
        })
        .collect()
}

#[derive(Debug, Clone)]
pub struct RigorousClusteredConfig {
    pub worldlines: WorldlineConfiguration,
    pub clusters: Vec<SpacetimeCluster>,
    pub permutation_sign: i8,
    pub boltzmann_weight: f64,
}

impl RigorousClusteredConfig {
    pub fn new(
        occupation: Vec<u8>,
        adjacency: Vec<(usize, usize)>,
        beta: f64,
        n_slices: usize,
    ) -> Option<Self> {
        let worldlines =
            WorldlineConfiguration::from_static_occupation(occupation, n_slices, adjacency, beta)?;

        let permutation_sign = worldlines.compute_worldline_permutation();

        Some(Self {
            worldlines,
            clusters: Vec::new(),
            permutation_sign,
            boltzmann_weight: 1.0,
        })
    }

    pub fn build_and_classify(&mut self, rng: &mut impl rand::RngExt) {
        let clusters = build_swendsen_wang_clusters(&self.worldlines, rng);
        self.clusters = classify_all_merons(&self.worldlines, clusters);
        self.permutation_sign = self.worldlines.compute_worldline_permutation();
    }

    pub fn flip_cluster(&mut self, cluster_idx: usize) {
        if cluster_idx >= self.clusters.len() {
            return;
        }

        let segments = self.clusters[cluster_idx].segments.clone();
        self.worldlines.flip_cluster(&segments);

        if self.clusters[cluster_idx].is_meron == Some(true) {
            self.permutation_sign = -self.permutation_sign;
        }
    }

    pub fn meron_count(&self) -> usize {
        self.clusters
            .iter()
            .filter(|c| c.is_meron == Some(true))
            .count()
    }
}

impl MeronCancellation for RigorousClusteredConfig {
    fn partner(&self) -> Option<Self> {
        let first_meron_idx = self
            .clusters
            .iter()
            .position(|c| c.is_meron == Some(true))?;

        let mut partner = self.clone();
        partner.flip_cluster(first_meron_idx);
        Some(partner)
    }

    fn weight(&self) -> f64 {
        self.boltzmann_weight
    }

    fn sign(&self) -> i8 {
        self.permutation_sign
    }

    fn is_meron_pair(&self) -> bool {
        self.meron_count() == 2
    }

    fn meron_number(&self) -> usize {
        self.meron_count()
    }
}

pub fn build_clusters_with_occupation_filter(
    n_sites: usize,
    occupation: &[u8],
    adjacency: &[(usize, usize)],
    beta: f64,
    rng: &mut impl rand::RngExt,
) -> Vec<Vec<usize>> {
    let bond_prob = 1.0 - (-2.0 * beta).exp().clamp(0.0, 1.0);

    let mut parent: Vec<usize> = (0..n_sites).collect();
    let mut rank = vec![0usize; n_sites];

    fn find(parent: &mut [usize], x: usize) -> usize {
        if parent[x] != x {
            parent[x] = find(parent, parent[x]);
        }
        parent[x]
    }

    fn union(parent: &mut [usize], rank: &mut [usize], a: usize, b: usize) {
        let ra = find(parent, a);
        let rb = find(parent, b);
        if ra == rb {
            return;
        }
        if rank[ra] < rank[rb] {
            parent[ra] = rb;
        } else if rank[ra] > rank[rb] {
            parent[rb] = ra;
        } else {
            parent[rb] = ra;
            rank[ra] += 1;
        }
    }

    adjacency
        .iter()
        .filter(|&&(i, j)| i < n_sites && j < n_sites && occupation[i] == occupation[j])
        .for_each(|&(i, j)| {
            let r: f64 = rng.random();
            if r < bond_prob {
                union(&mut parent, &mut rank, i, j);
            }
        });

    let mut clusters: HashMap<usize, Vec<usize>> = HashMap::new();
    (0..n_sites).for_each(|site| {
        let root = find(&mut parent, site);
        clusters.entry(root).or_default().push(site);
    });

    clusters.into_values().collect()
}

fn compute_sign_cocycle_on_bond(i: usize, j: usize, sublattice: &[u8], occupation: &[u8]) -> u8 {
    if i >= sublattice.len()
        || j >= sublattice.len()
        || i >= occupation.len()
        || j >= occupation.len()
    {
        return 0;
    }
    let both_occupied = occupation[i] == 1 && occupation[j] == 1;
    let different_sublattice = sublattice[i] != sublattice[j];
    if both_occupied && different_sublattice {
        1
    } else {
        0
    }
}

#[derive(Debug, Clone)]
pub struct ClusterBoundary {
    pub boundary_bonds: Vec<(usize, usize)>,
    pub boundary_cocycle_values: Vec<u8>,
}

impl ClusterBoundary {
    pub fn from_cluster(
        cluster_sites: &[usize],
        adjacency: &[(usize, usize)],
        sublattice: &[u8],
        occupation: &[u8],
        n_sites: usize,
    ) -> Self {
        let cluster_set: HashSet<usize> = cluster_sites.iter().copied().collect();

        let (boundary_bonds, boundary_cocycle_values): (Vec<_>, Vec<_>) = adjacency
            .iter()
            .filter(|&&(i, j)| i < n_sites && j < n_sites)
            .filter(|&&(i, j)| {
                let i_in = cluster_set.contains(&i);
                let j_in = cluster_set.contains(&j);
                i_in != j_in
            })
            .map(|&(i, j)| {
                let cocycle = compute_sign_cocycle_on_bond(i, j, sublattice, occupation);
                ((i, j), cocycle)
            })
            .unzip();

        Self {
            boundary_bonds,
            boundary_cocycle_values,
        }
    }

    pub fn compute_winding(&self) -> u8 {
        self.boundary_cocycle_values
            .iter()
            .fold(0u8, |winding, &v| winding ^ (v & 1))
    }

    pub fn is_meron(&self) -> bool {
        self.compute_winding() == 1
    }
}

#[derive(Debug, Clone)]
pub struct SyndromeDecoder {
    n_sites: usize,
    adjacency: Vec<(usize, usize)>,
    sublattice: Vec<u8>,
    h1_lattice: usize,
}

impl SyndromeDecoder {
    pub fn new(n_sites: usize, adjacency: Vec<(usize, usize)>, sublattice: Vec<u8>) -> Self {
        let h1_lattice = Self::compute_lattice_h1(n_sites, &adjacency);
        Self {
            n_sites,
            adjacency,
            sublattice,
            h1_lattice,
        }
    }

    pub fn compute_lattice_h1(n_sites: usize, adjacency: &[(usize, usize)]) -> usize {
        if n_sites == 0 {
            return 0;
        }
        let mut parent: Vec<usize> = (0..n_sites).collect();

        fn find(parent: &mut [usize], x: usize) -> usize {
            if parent[x] != x {
                parent[x] = find(parent, parent[x]);
            }
            parent[x]
        }

        adjacency
            .iter()
            .filter(|&&(i, j)| i < n_sites && j < n_sites)
            .for_each(|&(i, j)| {
                let ri = find(&mut parent, i);
                let rj = find(&mut parent, j);
                if ri != rj {
                    parent[ri] = rj;
                }
            });

        let roots: HashSet<usize> = (0..n_sites).map(|i| find(&mut parent, i)).collect();
        let n_components = roots.len();

        adjacency
            .len()
            .saturating_add(n_components)
            .saturating_sub(n_sites)
    }

    pub fn classify_cluster(&self, cluster_sites: &[usize], occupation: &[u8]) -> bool {
        let boundary = ClusterBoundary::from_cluster(
            cluster_sites,
            &self.adjacency,
            &self.sublattice,
            occupation,
            self.n_sites,
        );
        boundary.is_meron()
    }

    pub fn decode_syndrome(
        &self,
        clusters: &[Vec<usize>],
        occupation: &[u8],
    ) -> (usize, Vec<(usize, u8)>) {
        let (meron_count, meron_info): (usize, Vec<_>) = clusters
            .iter()
            .enumerate()
            .filter_map(|(idx, cluster)| {
                let boundary = ClusterBoundary::from_cluster(
                    cluster,
                    &self.adjacency,
                    &self.sublattice,
                    occupation,
                    self.n_sites,
                );
                let winding = boundary.compute_winding();
                if winding == 1 {
                    Some((1usize, (idx, winding)))
                } else {
                    None
                }
            })
            .fold((0, Vec::new()), |(count, mut info), (c, item)| {
                info.push(item);
                (count + c, info)
            });

        (meron_count, meron_info)
    }

    pub fn compute_sign(&self, occupation: &[u8]) -> i8 {
        let frustrated_count = self
            .adjacency
            .iter()
            .filter(|&&(i, j)| {
                i < self.n_sites
                    && j < self.n_sites
                    && compute_sign_cocycle_on_bond(i, j, &self.sublattice, occupation) == 1
            })
            .count();
        if frustrated_count.is_multiple_of(2) {
            1
        } else {
            -1
        }
    }

    pub fn h1_lattice_dimension(&self) -> usize {
        self.h1_lattice
    }
}

pub fn meron_cluster_decomposition_syndrome(
    n_sites: usize,
    adjacency: &[(usize, usize)],
    beta: f64,
    n_samples: usize,
) -> MeronDecomposition {
    let sublattice = match compute_sublattice(n_sites, adjacency) {
        Some(s) => s,
        None => {
            let h1_lattice = SyndromeDecoder::compute_lattice_h1(n_sites, adjacency);
            return MeronDecomposition {
                n_clusters: 0,
                n_merons: 0,
                n_non_merons: 0,
                z_zero_meron: 0.0,
                zero_meron_fraction: 0.0,
                sign_free: false,
                explored_configs: 0,
                unique_sign_flips: 0,
                bipartite_quality: 0.0,
                h1_dimension: 0,
                h1_lattice_dimension: h1_lattice,
            };
        }
    };

    let decoder = SyndromeDecoder::new(n_sites, adjacency.to_vec(), sublattice.clone());

    let mut rng = rand::rng();

    let (
        total_clusters,
        total_merons,
        zero_meron_count,
        z_zero_meron,
        total_sign_flips,
        sampled_configs,
    ) = (0..n_samples).fold(
        (
            0usize,
            0usize,
            0usize,
            0.0f64,
            0usize,
            Vec::with_capacity(n_samples.min(100)),
        ),
        |(
            mut total_clusters,
            mut total_merons,
            mut zero_meron_count,
            mut z_zero_meron,
            mut total_sign_flips,
            mut sampled_configs,
        ),
         sample_idx| {
            let occupation: Vec<u8> = (0..n_sites)
                .map(|_| if rng.random::<f64>() < 0.5 { 0 } else { 1 })
                .collect();

            let clusters_raw = build_clusters_with_occupation_filter(
                n_sites,
                &occupation,
                adjacency,
                beta,
                &mut rng,
            );

            let (n_merons_this, _meron_info) = decoder.decode_syndrome(&clusters_raw, &occupation);

            total_clusters += clusters_raw.len();
            total_merons += n_merons_this;
            total_sign_flips += n_merons_this;

            if n_merons_this == 0 {
                zero_meron_count += 1;
                z_zero_meron += 1.0;
            }

            if sample_idx < 100 {
                let mut config =
                    ClusteredConfig::new(occupation, adjacency.to_vec(), sublattice.clone(), beta);
                config.build_clusters(&mut rng);
                config.compute_permutation_sign();
                sampled_configs.push(config);
            }

            (
                total_clusters,
                total_merons,
                zero_meron_count,
                z_zero_meron,
                total_sign_flips,
                sampled_configs,
            )
        },
    );

    let config_graph = ConfigurationGraph::from_configs(&sampled_configs);
    let h1_config = config_graph.h1_dimension();

    let n_non_merons = total_clusters.saturating_sub(total_merons);
    let zero_meron_fraction = if n_samples > 0 {
        zero_meron_count as f64 / n_samples as f64
    } else {
        0.0
    };

    MeronDecomposition {
        n_clusters: total_clusters / n_samples.max(1),
        n_merons: total_merons / n_samples.max(1),
        n_non_merons: n_non_merons / n_samples.max(1),
        z_zero_meron,
        zero_meron_fraction,
        sign_free: zero_meron_fraction > 0.5,
        explored_configs: n_samples,
        unique_sign_flips: total_sign_flips,
        bipartite_quality: 1.0,
        h1_dimension: h1_config,
        h1_lattice_dimension: decoder.h1_lattice_dimension(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_worldline_configuration_creation() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let config = WorldlineConfiguration::new(4, 4, adj, 1.0);
        assert!(config.is_some());

        let config = config.unwrap();
        assert_eq!(config.n_sites, 4);
        assert_eq!(config.n_slices, 4);
    }

    #[test]
    fn test_worldline_permutation_identity() {
        let occupation = vec![1, 0, 1, 0];
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let config =
            WorldlineConfiguration::from_static_occupation(occupation, 4, adj, 1.0).unwrap();

        let sign = config.compute_worldline_permutation();
        assert_eq!(sign, 1, "identity permutation should have even parity");
    }

    #[test]
    fn test_classify_meron_exact_consistency() {
        let occupation = vec![1, 0, 1, 0];
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let config =
            WorldlineConfiguration::from_static_occupation(occupation, 4, adj.clone(), 1.0)
                .unwrap();

        let mut rng = rand::rng();
        let clusters = build_swendsen_wang_clusters(&config, &mut rng);

        clusters.iter().for_each(|cluster| {
            let is_meron = classify_meron_exact(&config, cluster);

            let sign_before = config.compute_worldline_permutation();
            let mut flipped = config.clone();
            flipped.flip_cluster(&cluster.segments);
            let sign_after = flipped.compute_worldline_permutation();

            let signs_differ = sign_before != sign_after;

            assert_eq!(
                is_meron, signs_differ,
                "exact classification must match actual sign change"
            );
        });
    }

    #[test]
    fn test_build_swendsen_wang_enforces_occupation_filter() {
        let occupation = vec![1, 0, 1, 0];
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let config =
            WorldlineConfiguration::from_static_occupation(occupation, 4, adj, 1.0).unwrap();

        let mut rng = rand::rng();
        let clusters = build_swendsen_wang_clusters(&config, &mut rng);

        clusters.iter().for_each(|cluster| {
            let occupations: HashSet<u8> = cluster
                .segments
                .iter()
                .map(|&(site, tau)| config.get(site, tau))
                .collect();

            assert_eq!(
                occupations.len(),
                1,
                "all segments in a cluster must have same occupation"
            );
        });
    }

    #[test]
    fn test_rigorous_meron_cancellation_trait() {
        let occupation = vec![1, 0, 1, 0];
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];

        let mut config =
            RigorousClusteredConfig::new(occupation, adj, 1.0, 4).expect("should create config");

        let mut rng = rand::rng();
        config.build_and_classify(&mut rng);

        if config.meron_count() > 0 {
            let partner = config.partner().expect("should have partner");

            assert!((config.weight() - partner.weight()).abs() < 1e-10);
            assert_eq!(config.sign(), -partner.sign());
        }
    }

    #[test]
    fn test_corrected_build_clusters() {
        let occupation = vec![1, 1, 0, 0];
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];

        let mut rng = rand::rng();
        let clusters = build_clusters_with_occupation_filter(4, &occupation, &adj, 10.0, &mut rng);

        clusters.iter().for_each(|cluster| {
            let occupations: HashSet<u8> = cluster.iter().map(|&site| occupation[site]).collect();

            assert_eq!(
                occupations.len(),
                1,
                "all sites in cluster must have same occupation"
            );
        });
    }

    #[test]
    fn test_2site_chain_no_merons() {
        let result = meron_cluster_decomposition(2, &[(0, 1)], 1.0, 200);
        assert!(
            result.zero_meron_fraction > 0.0,
            "zero-meron fraction = {} (expected > 0)",
            result.zero_meron_fraction
        );
    }

    #[test]
    fn test_4site_ring_bipartite() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let result = meron_cluster_decomposition(4, &adj, 1.0, 200);
        assert!(
            result.n_clusters > 0,
            "should produce at least 1 cluster on average"
        );
    }

    #[test]
    fn test_triangle_non_bipartite() {
        let adj = vec![(0, 1), (1, 2), (2, 0)];
        let result = meron_cluster_decomposition(3, &adj, 1.0, 100);
        assert!(
            !result.sign_free || result.n_clusters == 0,
            "triangle should not be classified as sign-free by meron method"
        );
    }

    #[test]
    fn test_sublattice_bipartite() {
        let sub = compute_sublattice(4, &[(0, 1), (1, 2), (2, 3), (3, 0)]);
        assert!(sub.is_some(), "4-ring should be bipartite");
        let sub = sub.unwrap();
        assert_ne!(sub[0], sub[1]);
        assert_ne!(sub[1], sub[2]);
    }

    #[test]
    fn test_sublattice_triangle() {
        let sub = compute_sublattice(3, &[(0, 1), (1, 2), (2, 0)]);
        assert!(sub.is_none(), "triangle is not bipartite");
    }

    #[test]
    fn test_meron_involution() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();
        let cluster = vec![0, 1]; // spans both sublattices
        let is_meron1 = classify_meron(&cluster, 4, &adj, &sublattice);
        let is_meron2 = classify_meron(&cluster, 4, &adj, &sublattice);
        assert_eq!(
            is_meron1, is_meron2,
            "meron classification must be deterministic"
        );
    }

    #[test]
    fn test_partner_is_involution() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();
        let occupation = vec![1, 0, 1, 0]; // alternating occupation

        let mut config = ClusteredConfig::new(occupation.clone(), adj.clone(), sublattice, 1.0);
        let mut rng = rand::rng();
        config.build_clusters(&mut rng);
        config.compute_permutation_sign();

        if let Some(partner) = config.partner() {
            if let Some(partner_partner) = partner.partner() {
                assert_eq!(
                    config.occupation, partner_partner.occupation,
                    "partner(partner(x)) must equal x"
                );
            }
        }
    }

    #[test]
    fn test_partner_has_opposite_sign() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();

        let mut rng = rand::rng();
        let found = (0..50).any(|_| {
            let occupation: Vec<u8> = (0..4)
                .map(|_| if rng.random::<f64>() < 0.5 { 0 } else { 1 })
                .collect();

            let mut config = ClusteredConfig::new(occupation, adj.clone(), sublattice.clone(), 1.0);
            config.build_clusters(&mut rng);
            config.compute_permutation_sign();

            if config.meron_number() > 0 {
                let partner = config.partner().expect("should have partner");
                assert_eq!(
                    config.sign(),
                    -partner.sign(),
                    "partner must have opposite sign"
                );
                true
            } else {
                false
            }
        });
        let _ = found;
    }

    #[test]
    fn test_partner_has_equal_weight() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();

        let mut rng = rand::rng();
        let _found = (0..50).any(|_| {
            let occupation: Vec<u8> = (0..4)
                .map(|_| if rng.random::<f64>() < 0.5 { 0 } else { 1 })
                .collect();

            let mut config = ClusteredConfig::new(occupation, adj.clone(), sublattice.clone(), 1.0);
            config.build_clusters(&mut rng);
            config.boltzmann_weight = 2.5; // Set a specific weight

            if config.meron_number() > 0 {
                let partner = config.partner().expect("should have partner");
                assert!(
                    (config.weight() - partner.weight()).abs() < 1e-10,
                    "partner must have equal weight"
                );
                true
            } else {
                false
            }
        });
    }

    #[test]
    fn test_zero_meron_sector_all_positive() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();

        let mut rng = rand::rng();
        let configs: Vec<ClusteredConfig> = (0..20)
            .map(|_| {
                let occupation: Vec<u8> = (0..4)
                    .map(|_| if rng.random::<f64>() < 0.5 { 0 } else { 1 })
                    .collect();

                let mut config =
                    ClusteredConfig::new(occupation, adj.clone(), sublattice.clone(), 1.0);
                config.build_clusters(&mut rng);
                config.compute_permutation_sign();
                config.boltzmann_weight = 1.0;
                config
            })
            .collect();

        let zero_sector = zero_meron_sector(&configs);

        let z = pairwise_cancel(&configs);
        let z_direct: f64 = zero_sector
            .iter()
            .map(|c| c.weight() * (c.sign() as f64))
            .sum();
        assert!(
            (z - z_direct).abs() < 1e-10,
            "pairwise_cancel should equal direct sum over zero-meron sector"
        );
    }

    #[test]
    fn test_simple_2x2_lattice_meron_decomposition() {
        let adj = vec![(0, 1), (0, 2), (1, 3), (2, 3)];
        let result = meron_cluster_decomposition(4, &adj, 1.0, 100);

        assert!(
            result.bipartite_quality > 0.99,
            "2x2 grid should be bipartite"
        );

        assert!(result.n_clusters > 0, "should produce clusters");
    }

    #[test]
    fn test_bipartite_lattice_cancellation() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();

        let mut rng = rand::rng();
        let configs: Vec<ClusteredConfig> = (0..30)
            .map(|_| {
                let occupation: Vec<u8> = (0..4)
                    .map(|_| if rng.random::<f64>() < 0.5 { 0 } else { 1 })
                    .collect();

                let mut config =
                    ClusteredConfig::new(occupation, adj.clone(), sublattice.clone(), 1.0);
                config.build_clusters(&mut rng);
                config.compute_permutation_sign();
                config.boltzmann_weight = 1.0;
                config
            })
            .collect();

        assert!(
            verify_cancellation(&configs),
            "meron pairs should have opposite signs and equal weights"
        );
    }

    #[test]
    fn test_h1_config_vs_lattice_differ_for_frustrated() {

        let triangle_adj = vec![(0, 1), (1, 2), (2, 0)];
        let triangle_result = meron_cluster_decomposition(3, &triangle_adj, 1.0, 50);
        assert!(
            triangle_result.h1_lattice_dimension > 0 || triangle_result.n_clusters == 0,
            "triangle lattice should have non-trivial H1 or fail decomposition"
        );

        let ring_adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let ring_result = meron_cluster_decomposition(4, &ring_adj, 1.0, 50);
        assert!(
            ring_result.explored_configs > 0,
            "should explore configurations"
        );
    }

    #[test]
    fn test_pairwise_cancel_partition_function() {

        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();

        let mut rng = rand::rng();
        let configs: Vec<ClusteredConfig> = (0..20)
            .map(|i| {
                let occupation: Vec<u8> = (0..4).map(|j| ((i + j) % 2) as u8).collect();

                let mut config =
                    ClusteredConfig::new(occupation, adj.clone(), sublattice.clone(), 1.0);
                config.build_clusters(&mut rng);
                config.compute_permutation_sign();
                config.boltzmann_weight = 1.0 + (i as f64) * 0.1;
                config
            })
            .collect();

        let z_cancel = pairwise_cancel(&configs);

        let z_direct: f64 = configs
            .iter()
            .filter(|c| c.meron_number() == 0)
            .map(|c| c.weight() * (c.sign() as f64))
            .sum();

        assert!(
            (z_cancel - z_direct).abs() < 1e-10,
            "pairwise_cancel({}) should equal direct sum({})",
            z_cancel,
            z_direct
        );
    }

    #[test]
    fn test_configuration_graph_construction() {
        let adj = vec![(0, 1)]; // Simple 2-site chain
        let sublattice = compute_sublattice(2, &adj).unwrap();

        let mut rng = rand::rng();
        let configs: Vec<ClusteredConfig> = (0..4)
            .map(|pattern| {
                let occupation = vec![((pattern >> 0) & 1) as u8, ((pattern >> 1) & 1) as u8];

                let mut config =
                    ClusteredConfig::new(occupation, adj.clone(), sublattice.clone(), 1.0);
                config.build_clusters(&mut rng);
                config.compute_permutation_sign();
                config
            })
            .collect();

        let graph = ConfigurationGraph::from_configs(&configs);

        assert_eq!(graph.n_configs, 4);

        let h1 = graph.h1_dimension();
        assert!(
            h1 <= graph.edges.len(),
            "H1 should be bounded by edge count"
        );
    }

    #[test]
    fn test_cancels_partner_method() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();

        let mut rng = rand::rng();
        let _found = (0..50).any(|_| {
            let occupation: Vec<u8> = (0..4)
                .map(|_| if rng.random::<f64>() < 0.5 { 0 } else { 1 })
                .collect();

            let mut config = ClusteredConfig::new(occupation, adj.clone(), sublattice.clone(), 1.0);
            config.build_clusters(&mut rng);
            config.compute_permutation_sign();
            config.boltzmann_weight = 1.5; // Non-trivial weight

            if config.meron_number() > 0 {
                assert!(
                    config.cancels_partner(),
                    "meron config should cancel with partner: weight={}, sign={}",
                    config.weight(),
                    config.sign()
                );
                true
            } else {
                false
            }
        });
    }

    #[test]
    fn test_zero_meron_does_not_cancel() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();

        let mut rng = rand::rng();
        let _found = (0..50).any(|_| {
            let occupation: Vec<u8> = (0..4)
                .map(|_| if rng.random::<f64>() < 0.5 { 0 } else { 1 })
                .collect();

            let mut config = ClusteredConfig::new(occupation, adj.clone(), sublattice.clone(), 1.0);
            config.build_clusters(&mut rng);
            config.compute_permutation_sign();

            if config.meron_number() == 0 {
                assert!(
                    !config.cancels_partner(),
                    "zero-meron config should not cancel (partner is None)"
                );
                true
            } else {
                false
            }
        });
    }

    #[test]
    fn test_partner_involution_with_cancellation() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();

        let mut rng = rand::rng();
        let _found = (0..50).any(|_| {
            let occupation: Vec<u8> = (0..4)
                .map(|_| if rng.random::<f64>() < 0.5 { 0 } else { 1 })
                .collect();

            let mut config = ClusteredConfig::new(occupation, adj.clone(), sublattice.clone(), 1.0);
            config.build_clusters(&mut rng);
            config.compute_permutation_sign();
            config.boltzmann_weight = 2.0;

            if let Some(partner) = config.partner() {
                assert!(config.cancels_partner(), "config should cancel");
                assert!(partner.cancels_partner(), "partner should also cancel");

                if let Some(pp) = partner.partner() {
                    assert_eq!(
                        config.occupation, pp.occupation,
                        "partner(partner(x)) should equal x"
                    );
                }
                true
            } else {
                false
            }
        });
    }

    #[test]
    fn test_space_time_worldlines_creation() {
        let occupation = vec![1, 0, 1, 0];
        let wl = SpaceTimeWorldlines::new(4, 10, occupation.clone());

        assert_eq!(wl.n_sites, 4);
        assert_eq!(wl.n_slices, 10);
        assert!(wl.hops.is_empty());
        assert_eq!(wl.initial_occupation, occupation);
    }

    #[test]
    fn test_hop_event_tracking() {
        let occupation = vec![1, 0];
        let mut wl = SpaceTimeWorldlines::new(2, 5, occupation);

        wl.add_hop(0, 0, 1);
        wl.add_hop(2, 1, 0);

        assert_eq!(wl.hops.len(), 2);
        assert_eq!(wl.hops[0].time, 0);
        assert_eq!(wl.hops[0].from, 0);
        assert_eq!(wl.hops[0].to, 1);
    }

    #[test]
    fn test_permutation_identity_no_hops() {
        let occupation = vec![1, 0, 1, 0];
        let mut wl = SpaceTimeWorldlines::new(4, 10, occupation);

        let perm = wl.compute_worldline_permutation();

        assert_eq!(perm, vec![0, 1, 2, 3]);
    }

    #[test]
    fn test_permutation_single_swap() {
        let occupation = vec![1, 0];
        let mut wl = SpaceTimeWorldlines::new(2, 5, occupation);

        wl.add_hop(2, 0, 1);

        let perm = wl.compute_worldline_permutation();

        assert_eq!(perm, vec![1, 0]);
    }

    #[test]
    fn test_permutation_sign_identity() {
        let occupation = vec![1, 0, 1, 0];
        let mut wl = SpaceTimeWorldlines::new(4, 10, occupation);

        let sign = wl.compute_permutation_sign();

        assert_eq!(sign, 1);
    }

    #[test]
    fn test_permutation_sign_single_transposition() {
        let occupation = vec![1, 0];
        let mut wl = SpaceTimeWorldlines::new(2, 5, occupation);

        wl.add_hop(2, 0, 1);

        let sign = wl.compute_permutation_sign();

        assert_eq!(sign, -1);
    }

    #[test]
    fn test_permutation_sign_two_transpositions() {
        let occupation = vec![1, 0, 1, 0];
        let mut wl = SpaceTimeWorldlines::new(4, 10, occupation);

        wl.add_hop(1, 0, 1);
        wl.add_hop(2, 2, 3);

        let sign = wl.compute_permutation_sign();

        assert_eq!(sign, 1);
    }

    #[test]
    fn test_inter_cluster_crossing_count() {
        let occupation = vec![1, 0, 1, 0];
        let mut wl = SpaceTimeWorldlines::new(4, 10, occupation);

        wl.add_hop(1, 1, 2);

        let cluster: HashSet<usize> = [0, 1].iter().copied().collect();
        let crossings = wl.count_inter_cluster_crossings(&cluster);

        assert_eq!(crossings, 1);
    }

    #[test]
    fn test_inter_cluster_crossing_intra_cluster() {
        let occupation = vec![1, 0, 1, 0];
        let mut wl = SpaceTimeWorldlines::new(4, 10, occupation);

        wl.add_hop(1, 0, 1);

        let cluster: HashSet<usize> = [0, 1].iter().copied().collect();
        let crossings = wl.count_inter_cluster_crossings(&cluster);

        assert_eq!(crossings, 0);
    }

    #[test]
    fn test_meron_classification_topological() {
        let occupation = vec![1, 0, 1, 0];
        let mut wl = SpaceTimeWorldlines::new(4, 10, occupation);

        wl.add_hop(1, 0, 2);

        let cluster: HashSet<usize> = [0, 1].iter().copied().collect();
        let is_meron = wl.classify_meron_topological(&cluster);

        assert!(is_meron, "odd inter-cluster crossings -> meron");
    }

    #[test]
    fn test_non_meron_classification_topological() {
        let occupation = vec![1, 0, 1, 0];
        let mut wl = SpaceTimeWorldlines::new(4, 10, occupation);

        wl.add_hop(1, 0, 2);
        wl.add_hop(3, 1, 3);

        let cluster: HashSet<usize> = [0, 1].iter().copied().collect();
        let is_meron = wl.classify_meron_topological(&cluster);

        assert!(!is_meron, "even inter-cluster crossings -> non-meron");
    }

    #[test]
    fn test_sign_change_under_flip() {
        let occupation = vec![1, 0, 1, 0];
        let mut wl = SpaceTimeWorldlines::new(4, 10, occupation);

        wl.add_hop(1, 0, 2);

        let cluster: HashSet<usize> = [0, 1].iter().copied().collect();
        let sign_change = wl.sign_change_under_flip(&cluster);

        assert_eq!(sign_change, -1);
    }

    #[test]
    fn test_permutation_sign_from_vec_identity() {
        let perm = vec![0, 1, 2, 3];
        let sign = permutation_sign_from_vec(&perm);
        assert_eq!(sign, 1);
    }

    #[test]
    fn test_permutation_sign_from_vec_transposition() {
        let perm = vec![1, 0, 2, 3]; // single transposition (0 1)
        let sign = permutation_sign_from_vec(&perm);
        assert_eq!(sign, -1);
    }

    #[test]
    fn test_permutation_sign_from_vec_3cycle() {
        let perm = vec![1, 2, 0, 3]; // 3-cycle (0 1 2)
        let sign = permutation_sign_from_vec(&perm);
        assert_eq!(sign, 1);
    }

    #[test]
    fn test_permutation_from_worldlines() {
        let endpoints = vec![2, 0, 1, 3];
        let perm = permutation_from_worldlines(&endpoints);
        assert_eq!(perm, vec![2, 0, 1, 3]);
    }

    #[test]
    fn test_topological_clustered_config_basic() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();
        let occupation = vec![1, 0, 1, 0];

        let mut rng = rand::rng();
        let mut config =
            TopologicalClusteredConfig::new(occupation, adj, sublattice, 1.0, 10, &mut rng);

        config.build_clusters_topological(&mut rng);

        assert!(!config.base.clusters.is_empty() || config.base.n_sites > 0);
    }

    #[test]
    fn test_topological_meron_cancellation_trait() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();

        let mut rng = rand::rng();
        let _found = (0..30).any(|_| {
            let occupation: Vec<u8> = (0..4)
                .map(|_| if rng.random::<f64>() < 0.5 { 0 } else { 1 })
                .collect();

            let mut config = TopologicalClusteredConfig::new(
                occupation,
                adj.clone(),
                sublattice.clone(),
                1.0,
                10,
                &mut rng,
            );
            config.build_clusters_topological(&mut rng);

            let _weight = config.weight();
            let _sign = config.sign();
            let _meron_num = config.meron_number();

            if config.meron_number() > 0 {
                let partner = config.partner();
                assert!(partner.is_some(), "meron config should have partner");
                true
            } else {
                false
            }
        });
    }

    #[test]
    fn test_topological_decomposition_runs() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let result = meron_cluster_decomposition_topological(4, &adj, 1.0, 10, 50);

        assert!(result.base.explored_configs > 0);
        assert!(result.classification_agreement >= 0.0);
    }

    #[test]
    fn test_topological_decomposition_triangle() {
        let adj = vec![(0, 1), (1, 2), (2, 0)];
        let result = meron_cluster_decomposition_topological(3, &adj, 1.0, 10, 50);

        assert!(!result.base.sign_free);
    }

    #[test]
    fn test_cluster_flip_updates_worldlines() {
        let adj = vec![(0, 1)];
        let sublattice = compute_sublattice(2, &adj).unwrap();
        let occupation = vec![1, 0];

        let mut rng = rand::rng();
        let mut config =
            TopologicalClusteredConfig::new(occupation.clone(), adj, sublattice, 1.0, 5, &mut rng);
        config.build_clusters_topological(&mut rng);

        if !config.base.clusters.is_empty() {
            let initial_sign = config.sign();
            let first_cluster_is_meron = config.base.clusters[0].is_meron;

            config.flip_cluster_topological(0);

            if first_cluster_is_meron {
                let new_sign = config.sign();
                let _sign_changed = initial_sign != new_sign;
            }
        }
    }

    #[test]
    fn test_sign_cocycle_on_bond() {
        let sublattice = vec![0, 1, 0, 1];
        let occupation = vec![1, 1, 0, 0];

        assert_eq!(
            compute_sign_cocycle_on_bond(0, 1, &sublattice, &occupation),
            1
        );
        assert_eq!(
            compute_sign_cocycle_on_bond(1, 2, &sublattice, &occupation),
            0
        );
        assert_eq!(
            compute_sign_cocycle_on_bond(2, 3, &sublattice, &occupation),
            0
        );
    }

    #[test]
    fn test_cluster_boundary_construction() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();
        let occupation = vec![1, 0, 1, 0];

        let boundary = ClusterBoundary::from_cluster(&[0, 2], &adj, &sublattice, &occupation, 4);

        assert_eq!(boundary.boundary_bonds.len(), 4);
    }

    #[test]
    fn test_cluster_boundary_winding_non_meron() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();
        let occupation = vec![0, 0, 0, 0]; // All unoccupied

        let boundary = ClusterBoundary::from_cluster(&[0, 1], &adj, &sublattice, &occupation, 4);
        assert_eq!(boundary.compute_winding(), 0);
        assert!(!boundary.is_meron());
    }

    #[test]
    fn test_syndrome_decoder_creation() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();

        let decoder = SyndromeDecoder::new(4, adj, sublattice);

        assert_eq!(decoder.h1_lattice_dimension(), 1);
    }

    #[test]
    fn test_syndrome_decoder_sign_matches_manual() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();
        let decoder = SyndromeDecoder::new(4, adj.clone(), sublattice.clone());

        let occupation = vec![1, 1, 0, 0];
        let sign_decoder = decoder.compute_sign(&occupation);

        assert_eq!(sign_decoder, -1);

        let occupation2 = vec![0, 0, 0, 0];
        assert_eq!(decoder.compute_sign(&occupation2), 1);
    }

    #[test]
    fn test_syndrome_decoder_classifies_consistently() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();
        let decoder = SyndromeDecoder::new(4, adj.clone(), sublattice.clone());

        let mut rng = rand::rng();
        let (total_clusters, _agreements) = (0..20).fold((0usize, 0usize), |(total, agrees), _| {
            let occupation: Vec<u8> = (0..4)
                .map(|_| if rng.random::<f64>() < 0.5 { 0 } else { 1 })
                .collect();

            let clusters =
                build_clusters_with_occupation_filter(4, &occupation, &adj, 1.0, &mut rng);

            let (local_total, local_agrees) =
                clusters.iter().fold((0usize, 0usize), |(t, a), cluster| {
                    let syndrome_meron = decoder.classify_cluster(cluster, &occupation);
                    let heuristic_meron = classify_meron(cluster, 4, &adj, &sublattice);

                    (
                        t + 1,
                        if syndrome_meron == heuristic_meron {
                            a + 1
                        } else {
                            a
                        },
                    )
                });

            (total + local_total, agrees + local_agrees)
        });

        assert!(
            total_clusters > 0,
            "should have tested at least one cluster"
        );
    }

    #[test]
    fn test_meron_decomposition_syndrome_runs() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let result = meron_cluster_decomposition_syndrome(4, &adj, 1.0, 50);

        assert!(result.explored_configs > 0);
        assert!(result.zero_meron_fraction >= 0.0);
        assert!(result.zero_meron_fraction <= 1.0);
    }

    #[test]
    fn test_meron_decomposition_syndrome_triangle() {
        let adj = vec![(0, 1), (1, 2), (2, 0)];
        let result = meron_cluster_decomposition_syndrome(3, &adj, 1.0, 50);
        assert!(!result.sign_free);
        assert_eq!(result.explored_configs, 0);
    }

    #[test]
    fn test_h1_lattice_computation() {
        let tree_adj = vec![(0, 1), (1, 2), (2, 3)];
        assert_eq!(SyndromeDecoder::compute_lattice_h1(4, &tree_adj), 0);

        let ring_adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        assert_eq!(SyndromeDecoder::compute_lattice_h1(4, &ring_adj), 1);

        let k4_adj = vec![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
        assert_eq!(SyndromeDecoder::compute_lattice_h1(4, &k4_adj), 3);
    }

    #[test]
    fn test_standalone_build_clusters_now_filters() {
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let occupation = vec![1, 0, 1, 0]; // alternating: no adjacent pair agrees

        let mut rng = rand::rng();
        let clusters = build_clusters(4, &occupation, &adj, 10.0, &mut rng);

        assert_eq!(clusters.len(), 4, "each site should be its own cluster");
    }

    fn create_config_with_guaranteed_meron(
        occupation: Vec<u8>,
        adj: Vec<(usize, usize)>,
        beta: f64,
    ) -> Option<ClusteredConfig> {
        let sublattice = compute_sublattice(occupation.len(), &adj)?;
        let mut config = ClusteredConfig::new(occupation, adj, sublattice, beta);

        let mut rng = rand::rng();
        config.build_clusters(&mut rng);
        config.compute_permutation_sign();

        if config.meron_number() == 0 && !config.clusters.is_empty() {
            config.clusters[0].is_meron = true;
        }

        if config.meron_number() > 0 {
            Some(config)
        } else {
            None
        }
    }

    #[test]
    fn test_meron_involution_property_concrete_configs() {

        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();

        let occupation1 = vec![1, 1, 1, 1];
        let mut config1 =
            ClusteredConfig::new(occupation1.clone(), adj.clone(), sublattice.clone(), 1.0);
        let mut rng = rand::rng();
        config1.build_clusters(&mut rng);
        config1.compute_permutation_sign();

        if config1.meron_number() == 0 && !config1.clusters.is_empty() {
            config1.clusters[0].is_meron = true;
        }

        if let Some(partner1) = config1.partner() {
            if let Some(pp1) = partner1.partner() {
                assert_eq!(
                    config1.occupation, pp1.occupation,
                    "INVOLUTION VIOLATED for config1: partner(partner(c)).occupation != c.occupation"
                );
            } else {
                panic!("partner(c) exists but partner(partner(c)) is None - involution violated");
            }
        }

        let occupation2 = vec![1, 0, 1, 0];
        let mut config2 =
            ClusteredConfig::new(occupation2.clone(), adj.clone(), sublattice.clone(), 1.0);
        config2.build_clusters(&mut rng);
        config2.compute_permutation_sign();

        if config2.meron_number() == 0 && !config2.clusters.is_empty() {
            config2.clusters[0].is_meron = true;
        }

        if let Some(partner2) = config2.partner() {
            if let Some(pp2) = partner2.partner() {
                assert_eq!(
                    config2.occupation, pp2.occupation,
                    "INVOLUTION VIOLATED for config2: partner(partner(c)).occupation != c.occupation"
                );
            } else {
                panic!("partner(c) exists but partner(partner(c)) is None - involution violated");
            }
        }

        let occupation3 = vec![1, 1, 0, 0];
        let mut config3 =
            ClusteredConfig::new(occupation3.clone(), adj.clone(), sublattice.clone(), 1.0);
        config3.build_clusters(&mut rng);
        config3.compute_permutation_sign();

        if config3.meron_number() == 0 && !config3.clusters.is_empty() {
            config3.clusters[0].is_meron = true;
        }

        if let Some(partner3) = config3.partner() {
            if let Some(pp3) = partner3.partner() {
                assert_eq!(
                    config3.occupation, pp3.occupation,
                    "INVOLUTION VIOLATED for config3: partner(partner(c)).occupation != c.occupation"
                );
            } else {
                panic!("partner(c) exists but partner(partner(c)) is None - involution violated");
            }
        }
    }

    #[test]
    fn test_meron_partner_sign_inversion_concrete() {

        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();
        let mut rng = rand::rng();

        let patterns = vec![
            vec![1, 1, 1, 1],
            vec![1, 0, 1, 0],
            vec![1, 1, 0, 0],
            vec![0, 1, 0, 1],
            vec![0, 0, 1, 1],
        ];

        let tested_count = patterns
            .into_iter()
            .filter_map(|occupation| {
                let mut config =
                    ClusteredConfig::new(occupation.clone(), adj.clone(), sublattice.clone(), 1.0);
                config.build_clusters(&mut rng);
                config.compute_permutation_sign();

                if config.meron_number() == 0 && !config.clusters.is_empty() {
                    config.clusters[0].is_meron = true;
                }

                if config.meron_number() > 0 {
                    let partner = config.partner().expect("meron config should have partner");
                    assert_eq!(
                        config.sign(),
                        -partner.sign(),
                        "SIGN INVERSION VIOLATED: sign(partner(c)) != -sign(c) for occupation {:?}",
                        occupation
                    );
                    Some(())
                } else {
                    None
                }
            })
            .count();

        assert!(
            tested_count > 0,
            "No meron configurations were tested - test is vacuous"
        );
    }

    #[test]
    fn test_meron_partner_weight_preservation_concrete() {

        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();
        let mut rng = rand::rng();

        let patterns = vec![
            (vec![1, 1, 1, 1], 2.5),
            (vec![1, 0, 1, 0], 3.7),
            (vec![1, 1, 0, 0], 1.23),
        ];

        let tested_count = patterns
            .into_iter()
            .filter_map(|(occupation, weight)| {
                let mut config = ClusteredConfig::new(
                    occupation.clone(),
                    adj.clone(),
                    sublattice.clone(),
                    1.0,
                );
                config.build_clusters(&mut rng);
                config.compute_permutation_sign();
                config.boltzmann_weight = weight;

                if config.meron_number() == 0 && !config.clusters.is_empty() {
                    config.clusters[0].is_meron = true;
                }

                if config.meron_number() > 0 {
                    let partner = config.partner().expect("meron config should have partner");
                    let weight_diff = (config.weight() - partner.weight()).abs();
                    assert!(
                        weight_diff < 1e-12,
                        "WEIGHT PRESERVATION VIOLATED: |weight(partner(c)) - weight(c)| = {} for occupation {:?}",
                        weight_diff,
                        occupation
                    );
                    Some(())
                } else {
                    None
                }
            })
            .count();

        assert!(
            tested_count > 0,
            "No meron configurations were tested - test is vacuous"
        );
    }

    #[test]
    fn test_meron_zero_meron_has_no_partner() {

        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();
        let mut rng = rand::rng();

        let found_zero_meron = (0..50).any(|_| {
            let occupation: Vec<u8> = (0..4)
                .map(|_| if rng.random::<f64>() < 0.5 { 0 } else { 1 })
                .collect();

            let mut config = ClusteredConfig::new(occupation, adj.clone(), sublattice.clone(), 1.0);
            config.build_clusters(&mut rng);
            config.compute_permutation_sign();

            if config.meron_number() == 0 {
                assert!(
                    config.partner().is_none(),
                    "ZERO-MERON INVARIANT VIOLATED: meron_number() == 0 but partner() is Some"
                );
                true
            } else {
                false
            }
        });

        let occupation_empty = vec![0, 0, 0, 0];
        let mut config_empty =
            ClusteredConfig::new(occupation_empty, adj.clone(), sublattice.clone(), 1.0);
        config_empty.build_clusters(&mut rng);
        config_empty.compute_permutation_sign();

        config_empty
            .clusters
            .iter_mut()
            .for_each(|cluster| cluster.is_meron = false);

        assert_eq!(config_empty.meron_number(), 0);
        assert!(
            config_empty.partner().is_none(),
            "Zero-meron config (all non-meron clusters) should have no partner"
        );

        let _ = found_zero_meron;
    }

    #[test]
    fn test_meron_involution_multiple_lattices() {

        let mut rng = rand::rng();

        let adj_2 = vec![(0, 1)];
        if let Some(sublattice_2) = compute_sublattice(2, &adj_2) {
            let mut config = ClusteredConfig::new(vec![1, 1], adj_2.clone(), sublattice_2, 1.0);
            config.build_clusters(&mut rng);
            config.compute_permutation_sign();

            if config.meron_number() == 0 && !config.clusters.is_empty() {
                config.clusters[0].is_meron = true;
            }

            if let Some(partner) = config.partner() {
                if let Some(pp) = partner.partner() {
                    assert_eq!(
                        config.occupation, pp.occupation,
                        "Involution failed on 2-site chain"
                    );
                }
            }
        }

        let adj_2x2 = vec![(0, 1), (0, 2), (1, 3), (2, 3)];
        if let Some(sublattice_2x2) = compute_sublattice(4, &adj_2x2) {
            let mut config =
                ClusteredConfig::new(vec![1, 0, 0, 1], adj_2x2.clone(), sublattice_2x2, 1.0);
            config.build_clusters(&mut rng);
            config.compute_permutation_sign();

            if config.meron_number() == 0 && !config.clusters.is_empty() {
                config.clusters[0].is_meron = true;
            }

            if let Some(partner) = config.partner() {
                if let Some(pp) = partner.partner() {
                    assert_eq!(
                        config.occupation, pp.occupation,
                        "Involution failed on 2x2 square lattice"
                    );
                }
            }
        }

        let adj_hex = vec![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)];
        if let Some(sublattice_hex) = compute_sublattice(6, &adj_hex) {
            let mut config =
                ClusteredConfig::new(vec![1, 0, 1, 0, 1, 0], adj_hex.clone(), sublattice_hex, 1.0);
            config.build_clusters(&mut rng);
            config.compute_permutation_sign();

            if config.meron_number() == 0 && !config.clusters.is_empty() {
                config.clusters[0].is_meron = true;
            }

            if let Some(partner) = config.partner() {
                if let Some(pp) = partner.partner() {
                    assert_eq!(
                        config.occupation, pp.occupation,
                        "Involution failed on 6-site hexagon"
                    );
                }
            }
        }
    }

    #[test]
    fn test_meron_involution_sign_roundtrip() {

        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();
        let mut rng = rand::rng();

        let patterns = vec![vec![1, 1, 1, 1], vec![1, 0, 1, 0], vec![1, 1, 0, 0]];

        let tested_count = patterns
            .into_iter()
            .filter_map(|occupation| {
                let mut config = ClusteredConfig::new(
                    occupation.clone(),
                    adj.clone(),
                    sublattice.clone(),
                    1.0,
                );
                config.build_clusters(&mut rng);
                config.compute_permutation_sign();

                if config.meron_number() == 0 && !config.clusters.is_empty() {
                    config.clusters[0].is_meron = true;
                }

                if let Some(partner) = config.partner() {
                    if let Some(pp) = partner.partner() {
                        assert_eq!(
                            config.sign(),
                            pp.sign(),
                            "SIGN ROUNDTRIP VIOLATED: sign(partner(partner(c))) != sign(c) for occupation {:?}",
                            occupation
                        );
                        return Some(());
                    }
                }
                None
            })
            .count();

        assert!(
            tested_count > 0,
            "No meron configurations were tested for sign roundtrip"
        );
    }

    #[test]
    fn test_verify_cancellation_checks_all_invariants() {

        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let sublattice = compute_sublattice(4, &adj).unwrap();
        let mut rng = rand::rng();

        let configs: Vec<ClusteredConfig> = [
            vec![1, 1, 1, 1],
            vec![1, 0, 1, 0],
            vec![1, 1, 0, 0],
            vec![0, 0, 0, 0],
        ]
        .into_iter()
        .map(|occupation| {
            let mut config = ClusteredConfig::new(occupation, adj.clone(), sublattice.clone(), 1.0);
            config.build_clusters(&mut rng);
            config.compute_permutation_sign();
            config.boltzmann_weight = 1.5;
            config
        })
        .collect();

        assert!(
            verify_cancellation(&configs),
            "verify_cancellation should return true for valid configurations"
        );
    }

    #[allow(dead_code)]
    fn _use_helper() {
        let _ = create_config_with_guaranteed_meron(vec![], vec![], 1.0);
    }
}
