import Gln.GaussianModel.Arakelov.Lattices.StandardLattice
import Gln.GaussianModel.Arakelov.MatrixModules.LegsAndSites
import Gln.GaussianModel.Arakelov.Digits.AdmissibleNumbers
import Gln.GaussianModel.Arakelov.Digits.Denominators
import Gln.GaussianModel.Arakelov.MatrixModules.MatrixEntries

noncomputable section

theorem Arakelov.Legs.mapRing_ofMatrix {τ : Maass.Scale} {Λ A B : Type} [Fintype Λ] [DecidableEq Λ] [CommRing A] [CommRing B] (φ : τ → A →+* B) (l : Λ ↪ GaussianFoundations.Site) (f) :
    mapRing φ (ofMatrix l f) = ofMatrix l fun i => (f i).map (φ i) := mk_congr fun i => (Rows.map_shift ..).trans (congrArg _ (by ext; rfl))

namespace Arakelov.Lattice
open GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Sheaf GaussianFoundations.Places Filter Topology MeasureTheory
open AdditiveSheafSize (region total)
open RankTwoForms.Planes (Adm Width)
open scoped ENNReal
variable [Ground] {x : Tame} {D E : L.Div} {μ : AdditiveSheafSize} {S : Set L.Place}

def finitePlaces : Set L.Place := {v | order matrices.infty v ≤ 0}

theorem measurable_finitePlaces : MeasurableSet finitePlaces := measurableSet_le (measurable_order _) measurable_const

abbrev AdditiveSheafSize.finite : AdditiveSheafSize := region finitePlaces 1

abbrev AdditiveSheafSize.infinite : AdditiveSheafSize := region finitePlacesᶜ 0

theorem adds_total : AdditiveSheafSize.Adds .finite .infinite total := by
  have := @AdditiveSheafSize.adds_region _ _ measurable_finitePlaces .univ 1 0
  rwa [add_zero, Set.univ_inter, ← Set.compl_eq_univ_sdiff] at this

theorem region_ideal (p : 0 ≤ D) (k) : (region S k).of ⊤ (ideal D) = ∫⁻ v in S, .ofReal (order D v) := by
  have z (v) : locLen (⊤ : L.Sheaf Unit) v = 0 := by simpa using locLen_sheaf (⊤ : L.Sub Unit) v
  have e : ∀ᵐ v, locLen (ideal D) v = order D v := (law_ideal p).mono fun v h => by
    rw [locLen, setIntegral_congr_fun measurableSet_Ioi (g := (Set.Iio (order D v)).indicator 1) fun a (m : 0 < a) => by
      by_cases n : a < order D v <;> simp [tail, h, Measure.real, sheafCorank_unit, sat_ideal, n, ENNReal.ofReal_lt_ofReal_iff_of_nonneg m.le]]
    simp [Set.Iio_inter_Ioi, order_nonneg]
  rw [AdditiveSheafSize.region_of le_top (by simp [sat_ideal]), hid, integral_congr_ae e]
  simpa [loc, z, height_ideal p, integral_order p] using lintegral_congr_ae (ae_restrict_of_ae (e.mono fun _ => congrArg ENNReal.ofReal))

theorem ae_order_disjoint (h : D ⊓ E = 0) : ∀ᵐ v : L.Place, order D v ≤ 0 ∨ order E v ≤ 0 := by
  have p : 0 ≤ D := h ▸ inf_le_left; have q : 0 ≤ E := h ▸ inf_le_right
  filter_upwards [law_ideal p, law_ideal q] with v a b
  have := tail_sup (I := ideal D) (I' := ideal E) ⟨∅, by simp, by simp⟩ v 0
  rw [← ideal_inf p q, h, ideal_zero, tail_top] at this
  by_contra! n; simp [tail, a, b, Measure.real, n] at this

theorem _root_.Arakelov.Tame.Within.has {V : Type} [AddCommGroup V] [Module Tame V] {N : Lat V} {v : V} (h : x.Within (D - E)) (p : 0 ≤ D) (q : 0 ≤ E)
    (k : Has N (ideal E) (.smulRight (.proj ()) v)) : Has N (ideal D) (.smulRight (.proj ()) (x • v)) := by
  have l := ideal_le_dom p q h
  simp only [Lin.Sub.pow_unit] at l
  refine .anti l ((Relates.has_iff (.zero fun u m => ?_) le_rfl).2 (k.anti (Lin.Sub.map_le_iff.2 inf_le_right)))
  have : u (.inl ()) * x = u (.inr ()) := Tame.ext <| app_ext fun w =>
    congrFun (Lin.Map.mem_graph.1 (show ev w u ∈ (toMap x.val).graph from (sat_sheaf x.bundle_hasMap_toMap).le (sat.mono inf_le_left (mem_vectors.1 m w)))) ()
  simp [← this, mul_smul]

theorem _root_.Arakelov.Tame.Within.mem_integers (h : x.Within D) (p : 0 ≤ D) (z : μ.of ⊤ (ideal D) = 0) : x ∈ μ.integers := by
  have := (h.mono (sub_zero D).ge).has (N := Arrows ∙ vec (1 : Tame)) p le_rfl ((Has.of_mem (Submodule.mem_span_singleton_self _)).anti le_top)
  rw [smul_eq_mul, mul_one] at this
  exact μ.gauge.le_closure_iff.2 (le_zero_iff.1 (μ.gauge_push.trans_le ((μ.piece_le this).trans z.le)))
    ⟨piece ⊤ .id, fun _ _ => Sieve.exists_on _ ⟨1, .one _, ofIntMatrix_one⟩, rfl⟩

theorem finite_infty {c : ℝ} (p : 0 ≤ c) : AdditiveSheafSize.finite.of ⊤ (ideal (c • matrices.infty)) = 0 := by
  rw [region_ideal (smul_nonneg p matrices.infty_nonneg), setLIntegral_eq_zero_iff measurable_finitePlaces (measurable_order _).ennreal_ofReal]
  filter_upwards [order_smul matrices.infty_nonneg p] with v e h using ENNReal.ofReal_of_nonpos (e ▸ mul_nonpos_of_nonneg_of_nonpos p h)

theorem infinite_of_disjoint (h : D ⊓ matrices.infty = 0) : AdditiveSheafSize.infinite.of ⊤ (ideal D) = 0 := by
  rw [region_ideal (h ▸ inf_le_left), setLIntegral_eq_zero_iff measurable_finitePlaces.compl (measurable_order _).ennreal_ofReal]
  filter_upwards [ae_order_disjoint h] with v e h using ENNReal.ofReal_of_nonpos (e.resolve_right h)

abbrev SmallNumber : (τ → Qbar) → Prop := matrices.Integral matrices.infty

variable [Plain] {m : Legs τ Qbar}

theorem exists_mor {Z T} (h : m ∈ Legs.sized (matrices.SizeOn Z D) T) : ∃ E : L.Div, (∀ z ∈ Z, E.1 z ≤ D.1 z) ∧ (toMap (admissibleSiteAction.op m)).Mor 0 fun _ => E := by
  obtain ⟨n, l, f, -, k⟩ := Legs.exists_legs (P := fun _ : Unit => matrices.SizeOn Z D) fun _ => h
  obtain ⟨E, le, s, -⟩ := RankTwoForms.Planes.Entries.exists_size (k ()).1
  exact ⟨E, le, mor_admissibleSiteAction ((k ()).2 ▸ Legs.ofMatrix_mem l s)⟩

theorem exists_mor_int {m : Legs τ ℤ} {T} (h : m ∈ Legs.sized Admissible T) :
    ∃ n : ℕ, (toMap (admissibleSiteAction.op (.mapRing (fun _ => Int.castRingHom _) m))).Mor 0 fun _ => (n : ℝ) • matrices.infty := by
  obtain ⟨n, l, f, -, k⟩ := Legs.exists_legs (P := fun _ : Unit => Admissible) fun _ => h
  obtain ⟨G, d, sub⟩ := Admissible.uniform (fun _ => Set.finite_range _) (Entries.iff_each.1 (k ()).1)
  obtain ⟨b, ⟨C, few⟩, le⟩ := ((d.seq Sigma.fst (f := fun p : Σ i, G i => p.2.1) (·.2.2)).map (Int.castRingHom ℂ)).norm_le
  refine ⟨2 * C, mor_admissibleSiteAction ?_⟩
  rw [← (k ()).2, Legs.mapRing_ofMatrix]
  refine Legs.ofMatrix_mem l fun x e => ?_
  obtain ⟨y, e⟩ := Eventually.choice (r := fun i (y : ℤ) => y ∈ G i ∧ y = x i) ((sub.and e).mono fun _ ⟨s, u, v, e⟩ => ⟨_, s ⟨(u, v), rfl⟩, e⟩)
  refine (Maass.AllFields.SizeOn.of_int fun c g => e.mono fun i e => ?_).congr (e.mono fun _ => And.right)
  have n : (1 : ℝ) ≤ τ.N i := mod_cast τ.N_pos i
  calc _ ≤ (C : ℝ) ^ (τ.N i + 1) := by simpa using (le ⟨i, _, e.1⟩).trans (Nat.cast_le.2 (few _))
    _ ≤ Real.exp C ^ (τ.N i + 1) := by gcongr; linarith [Real.add_one_le_exp C]
    _ ≤ _ := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast at g ⊢; nlinarith [C.cast_nonneg (α := ℝ)]

end Arakelov.Lattice
