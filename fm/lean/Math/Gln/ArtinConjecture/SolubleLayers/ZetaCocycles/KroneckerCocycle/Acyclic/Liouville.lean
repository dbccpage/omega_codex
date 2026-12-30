import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Acyclic.IntegralThetaRing
noncomputable section
open Set Module
open scoped Real ComplexOrder NNReal
namespace ArtinSoluble.Z.K.CechAcyclicity
variable {J I I' : Type} [Fintype J] {v : Valuation ℂ ℝ≥0} {D : AddSubgroup (J → ℂ)} {L L' : Submodule ℤ (J → ℂ)}
  {H H' H'' : Matrix J J ℂ} {y : AddChar L ℂ} {f g G : (J → ℂ) → ℂ} {x z : J → ℂ}

variable (v D) in
def Far (y : AddChar L ℂ) (κ : ℂ) : Prop :=
  ∀ c : Ch v D L, v (c.f 0) = 1 → ∀ f ∈ IntegralThetaSubgroup v D L c.H y, ∃ x ∈ D, v κ ≤ v (c.f x - f x)

theorem liouville {P : Type} [Fintype I] (t : Triv y L') (good : Good v D L') {κ : ℂ} (far : Far v D y κ)
    (B : Submodule v.integer (P → ℂ)) (d : I → Ch v D L) (hd : Covers v D fun i => (d i).f) (Ω : I → (J → ℂ) → P → ℂ)
    (reg : ∀ j p, (Ω j · p) ∈ NormalisedThetaFunctions₂ L y (d j).H) (glue : ∀ x ∈ D, ∀ i j, (d i).f x • Ω j x - (d j).f x • Ω i x ∈ B)
    {j : I} (hj : v ((d j).f 0) = 1) : κ • Ω j 0 ∈ B := by
  rcases eq_or_ne κ 0 with rfl | κ0
  · simp
  have sm {a : ℂ} (ha : v a ≤ 1) {u} (hu : u ∈ B) : a • u ∈ B := B.smul_mem ⟨a, ha⟩ hu
  have dv {a b : ℂ} (a0 : a ≠ 0) (le : v b ≤ v a) {u : P → ℂ} (hu : a • u ∈ B) : b • u ∈ B := by
    have := sm (a := b / a) (by simpa using div_le_one_of_le₀ le (by positivity)) hu
    rwa [smul_smul, div_mul_cancel₀ _ a0] at this
  have un {a : ℂ} (ha : v a = 1) {u : P → ℂ} (hu : a • u ∈ B) : u ∈ B := by simpa using dv (b := 1) (v_ne ha) (by simp [ha]) hu
  have (x) (hx : x ∈ D) : ∃ φ : P → ℂ, ∀ j, Ω j x - (d j).f x • φ ∈ B := by
    obtain ⟨i, hi⟩ := hd.tube x hx
    exact ⟨((d i).f x)⁻¹ • Ω i x, fun j => un hi (by rw [smul_sub, smul_comm _ ((d j).f x), smul_inv_smul₀ (v_ne hi)]; exact glue x hx i j)⟩
  choose! φ hφ using this
  have expand {s : Finset (J → ℂ)} {x} (hx : x ∈ D) (hs : ∀ u ∈ s, u ∈ D) {b : (J → ℂ) → ℂ} (hb : ∀ u, v (b u) ≤ 1)
      {O : (J → ℂ) → P → ℂ} {F : (J → ℂ) → ℂ} (hO : ∀ x ∈ D, O x - F x • φ x ∈ B) (e : ∀ p, O x p = ∑ u ∈ s, O u p * b u) :
      F x • φ x - ∑ u ∈ s, (F u * b u) • φ u ∈ B := by
    convert sub_mem (sum_mem fun u hu => sm (hb u) (hO u (hs u hu))) (hO x hx) using 1
    ext p; simp [e, sub_mul, mul_comm (b _), mul_right_comm _ (b _)]
  let d' (i) := (d i).down t
  obtain ⟨c, c0, hc⟩ : ∃ c : Ch v D L', v (c.f 0) = 1 ∧ ∀ x ∈ D, v (c.f x) = 1 → φ x - φ 0 ∈ B := by
    obtain ⟨M, hM, hI⟩ := good.strong d' hd (d' j).pol 0
    have pol := (d' j).pol.nsmul hM.ne'
    obtain ⟨s, b, hs, hb, hδ, he⟩ := good.basis (d' j) ⟨0, D.zero_mem, hj⟩ pol _ le_rfl
    have m := in_pow (d' j).mem M
    obtain ⟨u, hu, u1⟩ := exists_unit_term (s := s) (fun u hu => m.2 u (hs u hu).1) (fun u => (hb u).2 0 D.zero_mem)
      (by rw [← he _ m.1]; simp [d', Ch.down, hj])
    obtain ⟨g, hg, e⟩ := hI _ (hb u)
    have k (x) (hx : x ∈ D) (h1 : v (b u x) = 1) : φ x - φ u ∈ B := un h1 <| by
      have := expand hx (fun u hu => (hs u hu).1) (fun u => (hb u).2 x hx) (O := fun x => ∑ i, g i x • Ω i x) (F := b u)
        (fun x hx => by
          convert B.sum_mem (t := .univ) fun i _ => sm ((hg i).2 x hx) (hφ x hx i) using 1
          simp [e, smul_sub, Finset.sum_smul, mul_smul, d', Ch.down])
        fun p => by
          simpa using he _ (sum_mem (t := .univ) fun i _ => mul_mem_normalisedTheta (hg i).1 (t.nm (reg i p)) (sub_add_cancel _ _)) x
      rwa [Finset.sum_eq_single_of_mem u hu fun w hw n => by simp [hδ u hu w hw, n.symm], hδ u hu u hu, if_pos rfl, one_mul,
        ← smul_sub] at this
    exact ⟨⟨_, b u, pol, hb u⟩, u1, fun x hx h1 => by simpa using sub_mem (k x hx h1) (k 0 D.zero_mem u1)⟩
  obtain ⟨s, b, hs, hb, -, he⟩ := good.basis c ⟨0, D.zero_mem, c0⟩ (d' j).pol (NormalisedThetaFunctions₂ L y (d j).H) t.nm
  have hF : ∑ u ∈ s, (d j).f u • b u ∈ IntegralThetaSubgroup v D L (d j).H y := sum_mem fun u hu => in_smul ((d j).mem.2 u (hs u hu).1) (hb u)
  obtain ⟨x₁, hx₁, le⟩ := far (d j) hj _ hF
  obtain ⟨x, hx, x1, x0, mx⟩ := good.max (f := (d j).f - ∑ u ∈ s, (d j).f u • b u) c (d' j).pol (sub_mem (d' j).mem.1 (t.nm hF.1))
    (fun e => κ0 (by rw [← Pi.sub_apply, e] at le; simpa using le)) ⟨0, D.zero_mem, c0⟩
  have k0 : κ • φ 0 ∈ B := dv x0 (le.trans (mx x₁ hx₁)) <| by
    have h1 := expand hx (fun u hu => (hs u hu).1) (fun u => (hb u).2 x hx) (fun x hx => hφ x hx j) fun p => he _ (reg j p) x
    have h2 := B.sum_mem fun u hu => sm (v_mul ((d j).mem.2 u (hs u hu).1) ((hb u).2 x hx)) (hc u (hs u hu).1 (hs u hu).2)
    convert sub_mem (add_mem h1 h2) (sm ((d j).mem.2 x hx) (hc x hx x1)) using 1
    simp [smul_sub, sub_smul, Finset.sum_smul]
  convert add_mem (sm (le.trans (v.map_sub_le ((d j).mem.2 _ hx₁) (hF.2 _ hx₁))) (hφ 0 D.zero_mem j)) (sm hj.le k0) using 1
  module

theorem far_sub (a : L) (ha : a.1 ∈ D) (hy : v (y a) ≤ 1) : Far v D y (y a - 1) := fun c h1 f hf => by
  by_contra! n
  have e1 : c.f a = c.f 0 := by simpa using c.mem.1.2 a 0
  have e2 : f a = y a * f 0 := by simpa using hf.1.2 a 0
  have := v.map_sub_lt (n 0 D.zero_mem) (n a ha)
  rw [e1, e2, show c.f 0 - f 0 - (c.f 0 - y a * f 0) = (y a - 1) * f 0 by ring, map_mul] at this
  have l : v (f 0) < 1 := lt_of_not_ge fun l => this.not_ge (le_mul_of_one_le_right' l)
  have := n 0 D.zero_mem
  rw [v.map_sub_eq_of_lt_left (h1 ▸ l), h1] at this
  exact this.not_ge (v.map_sub_le hy (by simp))

end ArtinSoluble.Z.K.CechAcyclicity
