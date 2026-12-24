-- Exact finite Meron and Hubbard relational schema. AuthorityEffect: None.
-- Rational values are reduced TEXT fractions. Arithmetic is supplied by the
-- Python connection (qadd, qmul, qdiv, qabs, qsign, qpow, qsum, popcount).
-- Native INTEGER operations act only on bounded counts, masks, and signs.

CREATE TABLE bit(bit INTEGER PRIMARY KEY CHECK(bit IN (0, 1)));
INSERT INTO bit VALUES (0), (1);

CREATE TABLE experiment_metadata(key TEXT PRIMARY KEY, value TEXT NOT NULL);

CREATE TABLE hubbard_basis(state INTEGER PRIMARY KEY);
CREATE TABLE hubbard_hamiltonian(
  source INTEGER,
  target INTEGER,
  value TEXT,
  PRIMARY KEY (source, target)
);
CREATE INDEX hubbard_edge_source ON hubbard_hamiltonian(source);

CREATE TABLE scalar_matrix(
  side INTEGER,
  i INTEGER,
  j INTEGER,
  value TEXT,
  PRIMARY KEY (side, i, j)
);

CREATE TABLE dq_parameter(
  sites INTEGER,
  slices INTEGER,
  hs TEXT,
  fugacity TEXT,
  attractive INTEGER
);
CREATE TABLE dq_site(site INTEGER PRIMARY KEY);
CREATE TABLE dq_field(mask INTEGER PRIMARY KEY);
CREATE TABLE dq_kinetic(i INTEGER, j INTEGER, value TEXT, PRIMARY KEY (i, j));
CREATE TABLE dq_product(
  mask INTEGER,
  spin INTEGER,
  i INTEGER,
  j INTEGER,
  value TEXT,
  PRIMARY KEY (mask, spin, i, j)
);
CREATE TABLE dq_next(
  mask INTEGER,
  spin INTEGER,
  i INTEGER,
  j INTEGER,
  value TEXT,
  PRIMARY KEY (mask, spin, i, j)
);
CREATE TABLE dq_determinant(
  mask INTEGER,
  spin INTEGER,
  value TEXT,
  log_fugacity_derivative TEXT,
  PRIMARY KEY (mask, spin)
);

CREATE VIEW dq_weight AS
SELECT up.mask,
       up.value AS up,
       down.value AS down,
       qmul(
         qmul(up.value, down.value),
         CASE
           WHEN attractive = 1 THEN qpow(hs, sites * slices - 2 * popcount(up.mask))
           ELSE '1'
         END
       ) AS weight
FROM dq_determinant AS up
JOIN dq_determinant AS down
  ON down.mask = up.mask AND down.spin = 1
CROSS JOIN dq_parameter
WHERE up.spin = 0;

CREATE VIEW dq_number AS
SELECT up.mask,
       qdiv(
         qmul(
           qadd(
             qmul(up.log_fugacity_derivative, down.value),
             qmul(up.value, down.log_fugacity_derivative)
           ),
           CASE
             WHEN attractive = 1 THEN qpow(hs, sites * slices - 2 * popcount(up.mask))
             ELSE '1'
           END
         ),
         CAST(slices AS TEXT)
       ) AS numerator
FROM dq_determinant AS up
JOIN dq_determinant AS down
  ON down.mask = up.mask AND down.spin = 1
CROSS JOIN dq_parameter
WHERE up.spin = 0;

CREATE TABLE meron_parameter(
  sites INTEGER,
  times INTEGER,
  plaquettes INTEGER,
  horizontal TEXT
);
CREATE TABLE meron_node(node INTEGER, time INTEGER, site INTEGER, PRIMARY KEY (node));
CREATE TABLE meron_plaquette(
  pid INTEGER PRIMARY KEY,
  time INTEGER,
  x INTEGER,
  y INTEGER,
  a INTEGER,
  b INTEGER,
  c INTEGER,
  d INTEGER
);
CREATE TABLE meron_graph(gid INTEGER PRIMARY KEY, weight TEXT NOT NULL);
CREATE TABLE meron_edge(gid INTEGER, source INTEGER, target INTEGER);
CREATE TABLE meron_component(gid INTEGER, node INTEGER, root INTEGER, cluster INTEGER);
CREATE TABLE meron_orientation(gid INTEGER, mask INTEGER, k INTEGER, PRIMARY KEY (gid, mask));
CREATE TABLE meron_state(gid INTEGER, mask INTEGER, time INTEGER, state INTEGER, PRIMARY KEY (gid, mask, time));
CREATE TABLE meron_configuration(
  gid INTEGER,
  mask INTEGER,
  sign INTEGER,
  weight TEXT,
  PRIMARY KEY (gid, mask)
);

-- Reference sign is the mask-0 orientation. A cluster is a meron when flipping
-- only that cluster reverses the sign. The character prediction is that product.
CREATE VIEW meron_cluster_flag AS
SELECT b.gid,
       b.cluster,
       CASE WHEN c.sign = r.sign THEN 0 ELSE 1 END AS is_meron
FROM (
  SELECT gid, cluster FROM meron_component GROUP BY gid, cluster
) AS b
JOIN meron_configuration AS r ON r.gid = b.gid AND r.mask = 0
JOIN meron_configuration AS c ON c.gid = b.gid AND c.mask = (1 << b.cluster);

CREATE VIEW meron_meron_mask AS
SELECT gid,
       SUM(CASE WHEN is_meron = 1 THEN (1 << cluster) ELSE 0 END) AS mmask,
       SUM(is_meron) AS meron_count
FROM meron_cluster_flag
GROUP BY gid;

CREATE VIEW meron_invalid_character AS
SELECT c.gid,
       c.mask,
       c.sign AS actual,
       r.sign * CASE
         WHEN (popcount(c.mask & m.mmask) % 2) = 0 THEN 1
         ELSE -1
       END AS predicted
FROM meron_configuration AS c
JOIN meron_configuration AS r ON r.gid = c.gid AND r.mask = 0
JOIN meron_meron_mask AS m ON m.gid = c.gid
WHERE c.sign != r.sign * CASE
  WHEN (popcount(c.mask & m.mmask) % 2) = 0 THEN 1
  ELSE -1
END;

-- Column 0 is gid, column 2 is the meron count. reduced_weight is 2^k W on
-- meron-free graphs and 0 on every graph that has a meron.
CREATE VIEW meron_orbit AS
SELECT g.gid AS gid,
       ok.k AS k,
       COALESCE(m.meron_count, 0) AS meron_count,
       CASE
         WHEN COALESCE(m.meron_count, 0) = 0
           THEN qmul(g.weight, CAST((1 << ok.k) AS TEXT))
         ELSE '0'
       END AS reduced_weight
FROM meron_graph AS g
JOIN (
  SELECT gid, MAX(k) AS k FROM meron_orientation GROUP BY gid
) AS ok ON ok.gid = g.gid
LEFT JOIN meron_meron_mask AS m ON m.gid = g.gid;

-- Staggered occupation O = sum_{x,tau} (-1)^x (n_{x,tau} - 1/2).
CREATE VIEW meron_observable AS
SELECT s.gid,
       s.mask,
       qsum(
         qmul(
           CASE WHEN (n.site % 2) = 0 THEN '1' ELSE '-1' END,
           CASE WHEN ((s.state >> n.site) & 1) = 1 THEN '1/2' ELSE '-1/2' END
         )
       ) AS observable
FROM meron_state AS s
JOIN meron_node AS n ON n.time = s.time
GROUP BY s.gid, s.mask;

CREATE VIEW meron_staggered AS
SELECT c.gid, c.mask, c.sign, c.weight, o.observable
FROM meron_configuration AS c
JOIN meron_observable AS o ON o.gid = c.gid AND o.mask = c.mask;

-- a_j = |C_j| / 2. The signed O^2 numerator is W * sigma_0 * 2^k * coeff,
-- with coeff = sum_j a_j^2 on a meron-free graph, 2 a_i a_j on a two-meron
-- graph, and 0 otherwise.
CREATE VIEW meron_cluster_size AS
SELECT gid, cluster, COUNT(*) AS nnodes
FROM meron_component
GROUP BY gid, cluster;

CREATE VIEW meron_zero_coeff AS
SELECT gid, qdiv(CAST(SUM(nnodes * nnodes) AS TEXT), '4') AS coeff
FROM meron_cluster_size
GROUP BY gid;

CREATE VIEW meron_pair_coeff AS
SELECT f.gid AS gid,
       qdiv(CAST((2 * a1.nnodes * a2.nnodes) AS TEXT), '4') AS coeff
FROM meron_cluster_flag AS f
JOIN meron_cluster_flag AS g
  ON g.gid = f.gid AND g.cluster > f.cluster AND f.is_meron = 1 AND g.is_meron = 1
JOIN meron_cluster_size AS a1 ON a1.gid = f.gid AND a1.cluster = f.cluster
JOIN meron_cluster_size AS a2 ON a2.gid = g.gid AND a2.cluster = g.cluster
JOIN meron_meron_mask AS m ON m.gid = f.gid AND m.meron_count = 2;

CREATE VIEW meron_squared_orbit AS
SELECT g.gid AS gid,
       CASE
         WHEN COALESCE(m.meron_count, 0) = 0 THEN
           qmul(
             qmul(g.weight, CAST(r.sign AS TEXT)),
             qmul(CAST((1 << ok.k) AS TEXT), z.coeff)
           )
         WHEN COALESCE(m.meron_count, 0) = 2 THEN
           qmul(
             qmul(g.weight, CAST(r.sign AS TEXT)),
             qmul(CAST((1 << ok.k) AS TEXT), p.coeff)
           )
         ELSE '0'
       END AS numerator
FROM meron_graph AS g
JOIN meron_configuration AS r ON r.gid = g.gid AND r.mask = 0
JOIN (
  SELECT gid, MAX(k) AS k FROM meron_orientation GROUP BY gid
) AS ok ON ok.gid = g.gid
LEFT JOIN meron_meron_mask AS m ON m.gid = g.gid
LEFT JOIN meron_zero_coeff AS z ON z.gid = g.gid
LEFT JOIN meron_pair_coeff AS p ON p.gid = g.gid;
