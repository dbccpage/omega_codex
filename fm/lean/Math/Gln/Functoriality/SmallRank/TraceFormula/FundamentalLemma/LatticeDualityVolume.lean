import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FiniteQuotients
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisLatticeIdentity
section
open UnitaryTraceFormula.Fl Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.SchwartzProductAlgebras
variable {F : Type} [NormedField F] [Gd F]
variable {V V' : Type} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']

structure IsSymmNondegenerate (B : LinearMap.BilinForm F V) : Prop where
  sym : ∀ x y, B x y = B y x
  nd : ∀ y, (∀ x, B x y = 0) → y = 0

theorem IsSymmNondegenerate.nondeg {B : LinearMap.BilinForm F V} (h : IsSymmNondegenerate B) : B.Nondegenerate :=
  ⟨fun x hx => h.nd x fun y => by rw [h.sym]; exact hx y, h.nd⟩

theorem isLattice_span_basis {ι : Type} [Finite ι] (e : Basis ι F V) : Lat (F := F) (Sp (Set.range e)) := by
  refine ⟨Submodule.fg_span (Set.finite_range e), ?_⟩
  rw [Submodule.span_span_of_tower]; exact e.span_eq

section
variable [FiniteDimensional F V] {B : LinearMap.BilinForm F V}

theorem lat_perp (h : IsSymmNondegenerate B) {M : Submodule (oF F) V} (hM : Lat (F := F) M) : Lat (F := F) (perp (bf B) M) := by
  obtain ⟨n, e, a, -, he, -⟩ := adapted hM hM le_rfl
  have : perp (bf B) M = Sp (Set.range (B.dualBasis h.nondeg e)) := by
    rw [he]
    refine perp_span h.nd _ _ e.span_eq fun i j => ?_
    exact LinearMap.BilinForm.apply_dualBasis_right h.nondeg ⟨h.sym⟩ e i j
  rw [this]; exact isLattice_span_basis _

theorem latticeIndex_dual (h : IsSymmNondegenerate B) {M N : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) (hl : N ≤ M) :
    ix (perp (bf B) N) (perp (bf B) M) = ix M N := by
  obtain ⟨n, e, a, ha, he, hna⟩ := adapted hM hN hl
  have ha' : ∀ i, (a i : F) ≠ 0 := fun i e => ha i (Subtype.ext e)
  let d := B.dualBasis h.nondeg e
  have hd : ∀ i j, B (e i) (d j) = if i = j then 1 else 0 :=
    fun i j => LinearMap.BilinForm.apply_dualBasis_right h.nondeg ⟨h.sym⟩ e i j
  let w : Fin n → Fˣ := fun i => Units.mk0 (a i : F)⁻¹ (inv_ne_zero (ha' i))
  let e' : Basis (Fin n) F V := d.unitsSMul w
  have he' : ∀ i, e' i = (a i : F)⁻¹ • d i := fun i => by
    rw [Basis.unitsSMul_apply]; rfl
  let g : V ≃ₗ[F] V := e.equiv e' (Equiv.refl _)
  have hg : ∀ i, g (e i) = e' i := fun i => by simp [g]
  have sN : Submodule.span F (Set.range fun i => a i • e i) = ⊤ := by
    have := hN.2
    rw [hna, Submodule.span_span_of_tower] at this
    exact this
  have p1 : perp (bf B) N = mp g.toLinearMap M := by
    rw [hna, perp_span h.nd _ (fun i => e' i) sN, he, mp, Submodule.map_span]
    · congr 1
      ext x; simp [hg]
    · intro i j
      have : B (a i • e i) (e' j) = (a i : F) * ((a j : F)⁻¹ * B (e i) (d j)) := by
        rw [he']
        change B ((a i : F) • e i) _ = _
        simp
        ring
      rw [this, hd]
      by_cases hij : i = j
      · subst hij; simp [ha']
      · simp [hij]
  have p2 : perp (bf B) M = mp g.toLinearMap N := by
    rw [hna, he, perp_span h.nd _ (fun i => d i) e.span_eq hd, mp, Submodule.map_span]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    have : ∀ i, (g.toLinearMap.restrictScalars (oF F)) (a i • e i) = d i := by
      intro i
      change g ((a i : F) • e i) = d i
      rw [map_smul, hg, he', smul_smul, mul_inv_cancel₀ (ha' i), one_smul]
    simp only [this]
  rw [p1, p2, ix_mp_linearEquiv]

theorem latticeIndex_ratio {M₁ M₂ P : Submodule (oF F) V} (h1 : Lat (F := F) M₁) (h2 : Lat (F := F) M₂) (hP : Lat (F := F) P)
    (l1 : P ≤ M₁) (l2 : P ≤ M₂) : (ix M₁ M₂ : ℝ) / ix M₂ M₁ = ix M₁ P / ix M₂ P := by
  have hQ := lat_inf h1 h2
  have e1 := ix_eq_mul_of_le_of_le (le_inf l1 l2) (inf_le_left : M₁ ⊓ M₂ ≤ M₁)
  have e2 := ix_eq_mul_of_le_of_le (le_inf l1 l2) (inf_le_right : M₁ ⊓ M₂ ≤ M₂)
  have e3 := latticeIndex_inf M₁ M₂
  have e4 := latticeIndex_inf M₂ M₁
  rw [inf_comm] at e4
  rw [e3] at e1
  rw [e4] at e2
  rw [e1, e2]
  have : (0 : ℝ) < ix (M₁ ⊓ M₂) P := by exact_mod_cast latticeIndex_pos₂ hQ hP
  push_cast
  field_simp

theorem vol_le (h : IsSymmNondegenerate B) {M N : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) (hl : N ≤ M) :
    vol (bf B) M = ix M N * vol (bf B) N := by
  have hA := lat_perp h hM
  have hC := lat_perp h hN
  have hAC := perp_anti B hl
  have hP := lat_inf hN hA
  set A := perp (bf B) M
  set C := perp (bf B) N
  set P := N ⊓ A
  have lPN : P ≤ N := inf_le_left
  have lPA : P ≤ A := inf_le_right
  have r1 := latticeIndex_ratio hM hA hP (lPN.trans hl) lPA
  have r2 := latticeIndex_ratio hN hC hP lPN (lPA.trans hAC)
  have t1 := ix_eq_mul_of_le_of_le lPN hl
  have t2 := ix_eq_mul_of_le_of_le lPA hAC
  have t3 := latticeIndex_dual h hM hN hl
  unfold vol
  rw [r1, r2, t1, t2, t3]
  have p1 : (0 : ℝ) < ix M N := by exact_mod_cast latticeIndex_pos₂ hM hN
  have p2 : (0 : ℝ) < ix N P := by exact_mod_cast latticeIndex_pos₂ hN hP
  have p3 : (0 : ℝ) < ix A P := by exact_mod_cast latticeIndex_pos₂ hA hP
  have : ((ix N P * ix M N : ℕ) : ℝ) / (ix A P : ℝ) = (ix M N : ℝ) ^ 2 * ((ix N P : ℝ) / ((ix A P * ix M N : ℕ) : ℝ)) := by
    push_cast; field_simp
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq p1.le]
end

theorem finsum_fib {X Y : Type} (π : X → Y) (c : ℕ) (hc : 0 < c) (hf : ∀ y, Nat.card (π ⁻¹' {y}) = c) (g : Y → ℂ)
    (hg : (Function.support g).Finite) : ∑ᶠ x, g (π x) = c * ∑ᶠ y, g y := by
  have hfin : ∀ y, (π ⁻¹' {y}).Finite := fun y => by
    have : Finite (π ⁻¹' {y}) := Nat.finite_of_card_ne_zero (by rw [hf]; exact hc.ne')
    exact Set.toFinite _
  have hs : (Function.support fun x => g (π x)).Finite := by
    have : (Function.support fun x => g (π x)) ⊆ ⋃ y ∈ hg.toFinset, π ⁻¹' {y} := by
      intro x hx
      simp only [Set.mem_iUnion]
      exact ⟨π x, by simpa using hx, rfl⟩
    exact (Set.Finite.biUnion (Finset.finite_toSet _) fun y _ => hfin y).subset this
  rw [finsum_eq_sum_of_support_subset _ (s := hs.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ (s := hg.toFinset) (by simp)]
  rw [← Finset.sum_fiberwise_of_maps_to (t := hg.toFinset) (g := π) (by
    intro x hx; simpa using hx), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have : hs.toFinset.filter (fun x => π x = y) = (hfin y).toFinset := by
    ext x
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [h]; simpa using hy
  rw [this, Finset.sum_congr rfl (g := fun _ => g y) (by
    intro x hx
    have : π x = y := by simpa using hx
    rw [this])]
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [← hf y, Nat.card_eq_card_finite_toFinset (hfin y)]

def Per (M : Submodule (oF F) V) (Φ : V → ℂ) : Prop := ∀ x, ∀ m ∈ M, Φ (x + m) = Φ x

def LatticeQuotientSum (M : Submodule (oF F) V) (Φ : V → ℂ) : ℂ := ∑ᶠ x : V ⧸ M, Φ (Quotient.out x)

theorem Per.out {M : Submodule (oF F) V} {Φ : V → ℂ} (h : Per M Φ) (v : V) :
    Φ (Quotient.out (Submodule.Quotient.mk v : V ⧸ M)) = Φ v := by
  have e : (Submodule.Quotient.mk (Quotient.out (Submodule.Quotient.mk v : V ⧸ M)) : V ⧸ M) = Submodule.Quotient.mk v :=
    Quotient.out_eq _
  have hm := (Submodule.Quotient.eq M).1 e
  have := h v _ hm
  rwa [add_sub_cancel] at this

theorem supp_fin {M L : Submodule (oF F) V} (hM : Lat (F := F) M) (hL : Lat (F := F) L) :
    {y : V ⧸ M | Quotient.out y ∈ L}.Finite := by
  haveI := finite_latticeQuotient hL hM
  let f : (L ⧸ M.comap L.subtype) →ₗ[oF F] V ⧸ M := Submodule.mapQ _ _ L.subtype le_rfl
  refine (Set.finite_range f).subset fun y hy => ?_
  refine ⟨Submodule.Quotient.mk ⟨_, hy⟩, ?_⟩
  show (Submodule.Quotient.mk (Quotient.out y) : V ⧸ M) = y
  exact Quotient.out_eq _

theorem SS_support {M L : Submodule (oF F) V} (hM : Lat (F := F) M) (hL : Lat (F := F) L) {Φ : V → ℂ}
    (hs : ∀ x ∉ L, Φ x = 0) : (Function.support fun y : V ⧸ M => Φ (Quotient.out y)).Finite := by
  refine (supp_fin hM hL).subset fun y hy => ?_
  by_contra hc
  exact hy (hs _ hc)

theorem card_fib {M N : Submodule (oF F) V} (hl : N ≤ M) (y : V ⧸ M) :
    Nat.card ((Submodule.mapQ N M LinearMap.id (by simpa using hl)) ⁻¹' {y}) = ix M N := by
  set π := Submodule.mapQ N M LinearMap.id (by simpa using hl) with hπ
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  let f : M →ₗ[oF F] V ⧸ N := N.mkQ ∘ₗ M.subtype
  have hk : LinearMap.ker f = N.comap M.subtype := by
    ext x; simp [f]
  have e1 : ix M N = Nat.card (LinearMap.range f) := by
    unfold ix; rw [← hk]; exact Nat.card_congr f.quotKerEquivRange.toEquiv
  rw [e1]
  refine Nat.card_congr ⟨fun w => ⟨w.1 - Submodule.Quotient.mk v, ?_⟩, fun z => ⟨Submodule.Quotient.mk v + z.1, ?_⟩, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := w
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    have : (Submodule.Quotient.mk u : V ⧸ M) = Submodule.Quotient.mk v := hw
    have hm := (Submodule.Quotient.eq M).1 this
    exact ⟨⟨_, hm⟩, rfl⟩
  · obtain ⟨z, x, rfl⟩ := z
    show π _ = _
    have : π (f x) = 0 := by
      show (Submodule.Quotient.mk (x : V) : V ⧸ M) = 0
      exact (Submodule.Quotient.mk_eq_zero M).2 x.2
    rw [map_add, this, add_zero]; rfl
  · intro w; simp
  · intro z; simp

theorem latticeQuotientSum_of_le {M N L : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) (hL : Lat (F := F) L) (hl : N ≤ M)
    {Φ : V → ℂ} (hp : Per M Φ) (hs : ∀ x ∉ L, Φ x = 0) : LatticeQuotientSum N Φ = ix M N * LatticeQuotientSum M Φ := by
  unfold LatticeQuotientSum
  rw [← finsum_fib (Submodule.mapQ N M LinearMap.id (by simpa using hl)) (ix M N) (latticeIndex_pos₂ hM hN) (card_fib hl) _ (SS_support hM hL hs)]
  refine finsum_congr fun x => ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have e : Submodule.mapQ N M LinearMap.id (by simpa using hl) (Submodule.Quotient.mk v) = (Submodule.Quotient.mk v : V ⧸ M) := rfl
  rw [e, hp.out]
  have e2 : (Submodule.Quotient.mk (Quotient.out (Submodule.Quotient.mk v : V ⧸ N)) : V ⧸ N) = Submodule.Quotient.mk v :=
    Quotient.out_eq _
  have hm := hl ((Submodule.Quotient.eq N).1 e2)
  have := hp v _ hm
  rwa [add_sub_cancel] at this

section
variable [FiniteDimensional F V] {B : LinearMap.BilinForm F V}

theorem comp_le (h : IsSymmNondegenerate B) {M N L : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) (hL : Lat (F := F) L)
    (hl : N ≤ M) {Φ : V → ℂ} (hp : Per M Φ) (hs : ∀ x ∉ L, Φ x = 0) :
    (vol (bf B) M : ℂ) * LatticeQuotientSum M Φ = vol (bf B) N * LatticeQuotientSum N Φ := by
  rw [latticeQuotientSum_of_le hM hN hL hl hp hs, vol_le h hM hN hl]
  have : (ix M N : ℂ) ≠ 0 := by exact_mod_cast (latticeIndex_pos₂ hM hN).ne'
  push_cast; ring

theorem latticeIntegral_eq_of_lattice (h : IsSymmNondegenerate B) {M : Submodule (oF F) V} (hM : Lat (F := F) M) {Φ : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) (hp : Per M Φ) :
    sint (bf B) Φ = vol (bf B) M * LatticeQuotientSum M Φ := by
  obtain ⟨M₁, L, h1, hL, -, hp1, hs⟩ := hS
  have spec := Classical.epsilon_spec (p := fun M : Submodule (oF F) V => Lat (F := F) M ∧ ∀ x, ∀ m ∈ M, Φ (x + m) = Φ x) ⟨M₁, h1, hp1⟩
  unfold sint
  set M₀ := Classical.epsilon fun M : Submodule (oF F) V => Lat (F := F) M ∧ ∀ x, ∀ m ∈ M, Φ (x + m) = Φ x
  have hI := lat_inf spec.1 hM
  have a := comp_le h spec.1 hI hL inf_le_left spec.2 hs
  have b := comp_le h hM hI hL inf_le_right hp hs
  show (vol (bf B) M₀ : ℂ) * LatticeQuotientSum M₀ Φ = _
  rw [a, b]
end
end UnitaryTraceFormula.SchwartzProductAlgebras
end
end
section
open UnitaryTraceFormula.Fl Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.SchwartzProductAlgebras
variable {F : Type} [NormedField F] [Gd F]
variable {V V' : Type} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']

theorem lat_of_all {M : Submodule (oF F) V} (hf : M.FG) (h : ∀ x : V, ∃ r : oF F, r ≠ 0 ∧ r • x ∈ M) : Lat (F := F) M := by
  refine ⟨hf, top_le_iff.1 fun x _ => ?_⟩
  obtain ⟨r, hr, h1⟩ := h x
  have h4 : (r : F) ≠ 0 := fun e => hr (Subtype.ext e)
  have h5 : (r : F) • x ∈ Submodule.span F (M : Set V) := Submodule.subset_span h1
  exact (Submodule.smul_mem_iff _ h4).1 h5

theorem lat_sup {M N : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : N.FG) : Lat (F := F) (M ⊔ N) :=
  lat_of_all (hM.1.sup hN) fun x => by
    obtain ⟨r, hr, h⟩ := smul_mem_lat hM x
    exact ⟨r, hr, Submodule.mem_sup_left h⟩

theorem schwartz_mk_of_lattice {M L : Submodule (oF F) V} (hM : Lat (F := F) M) (hL : Lat (F := F) L) {Φ : V → ℂ} (hp : Per M Φ)
    (hs : ∀ x ∉ L, Φ x = 0) : IsSchwartzBruhat₄ (F := F) Φ :=
  ⟨M, L ⊔ M, hM, lat_sup hL hM.1, le_sup_right, hp, fun x hx => hs x fun h => hx (Submodule.mem_sup_left h)⟩

theorem schwartzBruhat_add {Φ Ψ : V → ℂ} (h1 : IsSchwartzBruhat₄ (F := F) Φ) (h2 : IsSchwartzBruhat₄ (F := F) Ψ) : IsSchwartzBruhat₄ (F := F) fun x => Φ x + Ψ x := by
  obtain ⟨M₁, L₁, a1, b1, -, p1, s1⟩ := h1
  obtain ⟨M₂, L₂, a2, b2, -, p2, s2⟩ := h2
  refine schwartz_mk_of_lattice (lat_inf a1 a2) (lat_sup b1 b2.1) (fun x m hm => ?_) fun x hx => ?_
  · simp only [p1 x m hm.1, p2 x m hm.2]
  · rw [s1 x fun h => hx (Submodule.mem_sup_left h), s2 x fun h => hx (Submodule.mem_sup_right h), add_zero]

theorem schwartzBruhat_smul (c : ℂ) {Φ : V → ℂ} (h1 : IsSchwartzBruhat₄ (F := F) Φ) : IsSchwartzBruhat₄ (F := F) fun x => c * Φ x := by
  obtain ⟨M₁, L₁, a1, b1, -, p1, s1⟩ := h1
  exact schwartz_mk_of_lattice a1 b1 (fun x m hm => by simp only [p1 x m hm]) fun x hx => by simp [s1 x hx]

theorem exists_lat [FiniteDimensional F V] : ∃ M : Submodule (oF F) V, Lat (F := F) M :=
  ⟨_, isLattice_span_basis (Module.finBasis F V)⟩

theorem schwartzBruhat_zero₂ [FiniteDimensional F V] : IsSchwartzBruhat₄ (F := F) fun _ : V => (0 : ℂ) := by
  obtain ⟨M, hM⟩ := exists_lat (F := F) (V := V)
  exact schwartz_mk_of_lattice hM hM (fun _ _ _ => rfl) fun _ _ => rfl

theorem schwartzBruhat_sum [FiniteDimensional F V] {ι : Type} (s : Finset ι) (Φ : ι → V → ℂ) (h : ∀ i ∈ s, IsSchwartzBruhat₄ (F := F) (Φ i)) :
    IsSchwartzBruhat₄ (F := F) fun x => ∑ i ∈ s, Φ i x := by
  induction s using Finset.induction_on with
  | empty => simpa using schwartzBruhat_zero₂
  | insert a s ha ih =>
    have : (fun x => ∑ i ∈ insert a s, Φ i x) = fun x => Φ a x + ∑ i ∈ s, Φ i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [this]
    exact schwartzBruhat_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

section
variable [FiniteDimensional F V] {B : LinearMap.BilinForm F V}

theorem schwartzIntegral_add (h : IsSymmNondegenerate B) {Φ Ψ : V → ℂ} (h1 : IsSchwartzBruhat₄ (F := F) Φ) (h2 : IsSchwartzBruhat₄ (F := F) Ψ) :
    sint (bf B) (fun x => Φ x + Ψ x) = sint (bf B) Φ + sint (bf B) Ψ := by
  have h3 := schwartzBruhat_add h1 h2
  obtain ⟨M₁, L₁, a1, b1, -, p1, s1⟩ := id h1
  obtain ⟨M₂, L₂, a2, b2, -, p2, s2⟩ := id h2
  have hM := lat_inf a1 a2
  have q1 : Per (M₁ ⊓ M₂) Φ := fun x m hm => p1 x m hm.1
  have q2 : Per (M₁ ⊓ M₂) Ψ := fun x m hm => p2 x m hm.2
  have q3 : Per (M₁ ⊓ M₂) (fun x => Φ x + Ψ x) := fun x m hm => by simp only [q1 x m hm, q2 x m hm]
  rw [latticeIntegral_eq_of_lattice h hM h3 q3, latticeIntegral_eq_of_lattice h hM h1 q1, latticeIntegral_eq_of_lattice h hM h2 q2, ← mul_add]
  congr 1
  exact finsum_add_distrib (SS_support hM b1 s1) (SS_support hM b2 s2)

theorem schwartzIntegral_smul (h : IsSymmNondegenerate B) (c : ℂ) {Φ : V → ℂ} (h1 : IsSchwartzBruhat₄ (F := F) Φ) :
    sint (bf B) (fun x => c * Φ x) = c * sint (bf B) Φ := by
  have h3 := schwartzBruhat_smul c h1
  obtain ⟨M₁, L₁, a1, b1, -, p1, s1⟩ := id h1
  have q3 : Per M₁ (fun x => c * Φ x) := fun x m hm => by simp only [p1 x m hm]
  rw [latticeIntegral_eq_of_lattice h a1 h3 q3, latticeIntegral_eq_of_lattice h a1 h1 p1, mul_left_comm]
  congr 1
  exact (mul_finsum _ _).symm

theorem latticeIntegral_zero (h : IsSymmNondegenerate B) : sint (bf B) (fun _ : V => (0 : ℂ)) = 0 := by
  have := schwartzIntegral_smul h 0 (schwartzBruhat_zero₂ (F := F) (V := V))
  simpa using this

theorem latticeIntegral_sum (h : IsSymmNondegenerate B) {ι : Type} (s : Finset ι) (Φ : ι → V → ℂ) (hs : ∀ i ∈ s, IsSchwartzBruhat₄ (F := F) (Φ i)) :
    sint (bf B) (fun x => ∑ i ∈ s, Φ i x) = ∑ i ∈ s, sint (bf B) (Φ i) := by
  induction s using Finset.induction_on with
  | empty => simpa using latticeIntegral_zero h
  | insert a s ha ih =>
    have hs' : ∀ i ∈ s, IsSchwartzBruhat₄ (F := F) (Φ i) := fun i hi => hs i (Finset.mem_insert_of_mem hi)
    have : (fun x => ∑ i ∈ insert a s, Φ i x) = fun x => Φ a x + ∑ i ∈ s, Φ i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [this, schwartzIntegral_add h (hs a (Finset.mem_insert_self _ _)) (schwartzBruhat_sum s Φ hs'), ih hs', Finset.sum_insert ha]

variable {ϖ : F} {ψ : AddChar F ℂ}

theorem schwartzBruhat_mul_addChar (h : IsSymmNondegenerate B) (hψ : HasUnitConductor₂ ϖ ψ) {Φ : V → ℂ} (h1 : IsSchwartzBruhat₄ (F := F) Φ) (y : V) :
    IsSchwartzBruhat₄ (F := F) fun x => Φ x * ψ (bf B x y) := by
  obtain ⟨M₁, L₁, a1, b1, -, p1, s1⟩ := h1
  have hy := lat_sup a1 (Submodule.fg_span_singleton (R := oF F) y)
  have hP := lat_perp h hy
  refine schwartz_mk_of_lattice (lat_inf a1 hP) b1 (fun x m hm => ?_) fun x hx => by simp [s1 x hx]
  have h2 : ‖B y m‖ ≤ 1 := (mem_perp B _ _).1 hm.2 y (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))
  have h3 : ψ (B m y) = 1 := hψ.1 _ (by rw [h.sym]; exact h2)
  simp only [bf, map_add, LinearMap.add_apply, AddChar.map_add_eq_mul, h3, mul_one, p1 x m hm.1]

theorem four_add (h : IsSymmNondegenerate B) (hψ : HasUnitConductor₂ ϖ ψ) {Φ Ψ : V → ℂ} (h1 : IsSchwartzBruhat₄ (F := F) Φ) (h2 : IsSchwartzBruhat₄ (F := F) Ψ) (y : V) :
    four (bf B) ψ (fun x => Φ x + Ψ x) y = four (bf B) ψ Φ y + four (bf B) ψ Ψ y := by
  unfold four
  rw [← schwartzIntegral_add h (schwartzBruhat_mul_addChar h hψ h1 y) (schwartzBruhat_mul_addChar h hψ h2 y)]
  congr 1; funext x; ring

theorem four_smul (h : IsSymmNondegenerate B) (hψ : HasUnitConductor₂ ϖ ψ) (c : ℂ) {Φ : V → ℂ} (h1 : IsSchwartzBruhat₄ (F := F) Φ) (y : V) :
    four (bf B) ψ (fun x => c * Φ x) y = c * four (bf B) ψ Φ y := by
  unfold four
  rw [← schwartzIntegral_smul h c (schwartzBruhat_mul_addChar h hψ h1 y)]
  congr 1; funext x; ring

theorem four_sum (h : IsSymmNondegenerate B) (hψ : HasUnitConductor₂ ϖ ψ) {ι : Type} (s : Finset ι) (Φ : ι → V → ℂ) (hs : ∀ i ∈ s, IsSchwartzBruhat₄ (F := F) (Φ i)) (y : V) :
    four (bf B) ψ (fun x => ∑ i ∈ s, Φ i x) y = ∑ i ∈ s, four (bf B) ψ (Φ i) y := by
  unfold four
  rw [← latticeIntegral_sum h s _ fun i hi => schwartzBruhat_mul_addChar h hψ (hs i hi) y]
  congr 1; funext x; rw [Finset.sum_mul]
end

section
variable [FiniteDimensional F V] [FiniteDimensional F V'] {B : LinearMap.BilinForm F V} {B' : LinearMap.BilinForm F V'}

theorem schwartzBruhat_comp_linearEquiv (g : V ≃ₗ[F] V') {Φ : V' → ℂ} (h : IsSchwartzBruhat₄ (F := F) Φ) : IsSchwartzBruhat₄ (F := F) fun x => Φ (g x) := by
  obtain ⟨M, L, a, b, -, p, s⟩ := h
  refine schwartz_mk_of_lattice (lat_map g.symm a) (lat_map g.symm b) (fun x m hm => ?_) fun x hx => ?_
  · obtain ⟨m', hm', rfl⟩ := hm
    have : g (x + (g.symm.toLinearMap.restrictScalars (oF F)) m') = g x + m' := by simp
    rw [this, p _ _ hm']
  · refine s _ fun h => hx ⟨g x, h, by simp⟩

theorem perp_map (g : V ≃ₗ[F] V') (hB : ∀ x y, B' (g x) (g y) = B x y) (M : Submodule (oF F) V) :
    perp (bf B') (mp g.toLinearMap M) = mp g.toLinearMap (perp (bf B) M) := by
  ext y
  rw [mem_perp]
  constructor
  · intro h
    refine ⟨g.symm y, (mem_perp _ _ _).2 fun x hx => ?_, by simp⟩
    have := h (g x) ⟨x, hx, rfl⟩
    rwa [← g.apply_symm_apply y, hB] at this
  · rintro ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
    have := (mem_perp _ _ _).1 hy x hx
    rw [← hB] at this
    exact this

theorem vol_map (g : V ≃ₗ[F] V') (hB : ∀ x y, B' (g x) (g y) = B x y) (M : Submodule (oF F) V) :
    vol (bf B') (mp g.toLinearMap M) = vol (bf B) M := by
  unfold vol
  rw [perp_map g hB, ix_mp_linearEquiv, ix_mp_linearEquiv]

theorem SS_mp_eq_SS_comp (g : V ≃ₗ[F] V') (M : Submodule (oF F) V) {Φ : V' → ℂ} (hp : Per (mp g.toLinearMap M) Φ)
    (hp2 : Per M fun x => Φ (g x)) : LatticeQuotientSum (mp g.toLinearMap M) Φ = LatticeQuotientSum M fun x => Φ (g x) := by
  unfold LatticeQuotientSum
  let e : (V ⧸ M) ≃ₗ[oF F] (V' ⧸ mp g.toLinearMap M) :=
    Submodule.Quotient.equiv M (mp g.toLinearMap M) (g.restrictScalars (oF F)) rfl
  rw [← finsum_comp_equiv e.toEquiv]
  refine finsum_congr fun x => ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have e2 : e.toEquiv (Submodule.Quotient.mk v) = Submodule.Quotient.mk (g v) := rfl
  rw [e2, hp.out]; exact (hp2.out v).symm

theorem latticeIntegral_map_linearEquiv (g : V ≃ₗ[F] V') (hB : ∀ x y, B' (g x) (g y) = B x y) (h : IsSymmNondegenerate B) (h' : IsSymmNondegenerate B') {Φ : V' → ℂ}
    (hS : IsSchwartzBruhat₄ (F := F) Φ) : sint (bf B') Φ = sint (bf B) fun x => Φ (g x) := by
  obtain ⟨M, L, a, b, -, p, s⟩ := id hS
  have hS2 := schwartzBruhat_comp_linearEquiv g hS
  have a2 := lat_map g.symm a
  have ee : mp g.toLinearMap (mp g.symm.toLinearMap M) = M := by
    ext x; simp [mp]
  have p2 : Per (mp g.symm.toLinearMap M) fun x => Φ (g x) := by
    rintro x _ ⟨m, hm, rfl⟩
    have : g (x + (g.symm.toLinearMap.restrictScalars (oF F)) m) = g x + m := by simp
    show Φ (g _) = Φ (g x)
    rw [this, p _ _ hm]
  have p3 : Per (mp g.toLinearMap (mp g.symm.toLinearMap M)) Φ := by rw [ee]; exact p
  have a3 : Lat (F := F) (mp g.toLinearMap (mp g.symm.toLinearMap M)) := by rw [ee]; exact a
  rw [latticeIntegral_eq_of_lattice h' a3 hS p3, latticeIntegral_eq_of_lattice h a2 hS2 p2, vol_map g hB, SS_mp_eq_SS_comp g _ p3 p2]

theorem four_map (g : V ≃ₗ[F] V') (hB : ∀ x y, B' (g x) (g y) = B x y) (h : IsSymmNondegenerate B) (h' : IsSymmNondegenerate B') {ϖ : F} {ψ : AddChar F ℂ}
    (hψ : HasUnitConductor₂ ϖ ψ) {Φ : V' → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) (y : V) :
    four (bf B') ψ Φ (g y) = four (bf B) ψ (fun x => Φ (g x)) y := by
  unfold four
  rw [latticeIntegral_map_linearEquiv g hB h h' (schwartzBruhat_mul_addChar h' hψ hS _)]
  congr 1; funext x
  simp only [bf, hB]
end
end UnitaryTraceFormula.SchwartzProductAlgebras
end
end
section
open UnitaryTraceFormula.Fl Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.SchwartzProductAlgebras
variable {F : Type} [NormedField F] [Gd F]
variable {V V' : Type} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']

theorem finsum_prod_mul {X Y : Type} {f : X → ℂ} {g : Y → ℂ} (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) : ∑ᶠ p : X × Y, f p.1 * g p.2 = (∑ᶠ x, f x) * ∑ᶠ y, g y := by
  rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ (s := hg.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ (s := hf.toFinset ×ˢ hg.toFinset) (by
      intro p hp
      have h1 : f p.1 ≠ 0 := fun e => hp (by simp [e])
      have h2 : g p.2 ≠ 0 := fun e => hp (by simp [e])
      simp [h1, h2]), Finset.sum_mul_sum, Finset.sum_product]

theorem fg_le {M P : Submodule (oF F) V} (hM : M.FG) (h : P ≤ M) : P.FG := by
  haveI : Module.Finite (oF F) M := Module.Finite.iff_fg.2 hM
  haveI : IsNoetherian (oF F) M := isNoetherian_of_isNoetherianRing_of_finite _ _
  have : (P.comap M.subtype).FG := IsNoetherian.noetherian _
  have h2 := this.map M.subtype
  rwa [Submodule.map_comap_subtype, inf_eq_right.2 h] at h2

theorem lat_prod {M₁ : Submodule (oF F) V} {M₂ : Submodule (oF F) V'} (h1 : Lat (F := F) M₁) (h2 : Lat (F := F) M₂) :
    Lat (F := F) (M₁.prod M₂) :=
  lat_of_all (h1.1.prod h2.1) fun x => by
    obtain ⟨r, hr, a⟩ := smul_mem_lat h1 x.1
    obtain ⟨s, hs, b⟩ := smul_mem_lat h2 x.2
    refine ⟨r * s, mul_ne_zero hr hs, ?_, ?_⟩
    · show (r * s) • x.1 ∈ M₁
      rw [mul_comm, mul_smul]; exact M₁.smul_mem _ a
    · show (r * s) • x.2 ∈ M₂
      rw [mul_smul]; exact M₂.smul_mem _ b

theorem latticeIndex_prod_eq_mul (M₁ N₁ : Submodule (oF F) V) (M₂ N₂ : Submodule (oF F) V') :
    ix (M₁.prod M₂) (N₁.prod N₂) = ix M₁ N₁ * ix M₂ N₂ := by
  let G := M₁.prod M₂
  let c1 : G →ₗ[oF F] M₁ := LinearMap.codRestrict M₁ (LinearMap.fst (oF F) V V' ∘ₗ G.subtype) fun x => x.2.1
  let c2 : G →ₗ[oF F] M₂ := LinearMap.codRestrict M₂ (LinearMap.snd (oF F) V V' ∘ₗ G.subtype) fun x => x.2.2
  let f : G →ₗ[oF F] (M₁ ⧸ N₁.comap M₁.subtype) × (M₂ ⧸ N₂.comap M₂.subtype) :=
    ((N₁.comap M₁.subtype).mkQ ∘ₗ c1).prod ((N₂.comap M₂.subtype).mkQ ∘ₗ c2)
  have hs : Function.Surjective f := by
    rintro ⟨z₁, z₂⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z₁
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ z₂
    exact ⟨⟨(a.1, b.1), a.2, b.2⟩, rfl⟩
  have hk : LinearMap.ker f = (N₁.prod N₂).comap G.subtype := by
    ext x
    rw [LinearMap.mem_ker, show f x = (Submodule.Quotient.mk (c1 x), Submodule.Quotient.mk (c2 x)) from rfl,
      Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
    rfl
  unfold ix
  rw [← Nat.card_prod, ← hk]
  exact Nat.card_congr (f.quotKerEquivOfSurjective hs).toEquiv

theorem SS_prod_lattice {M₁ : Submodule (oF F) V} {M₂ : Submodule (oF F) V'} {L₁ : Submodule (oF F) V} {L₂ : Submodule (oF F) V'}
    (a1 : Lat (F := F) M₁) (a2 : Lat (F := F) M₂) (b1 : Lat (F := F) L₁) (b2 : Lat (F := F) L₂)
    {Φ₁ : V → ℂ} {Φ₂ : V' → ℂ} (p1 : Per M₁ Φ₁) (p2 : Per M₂ Φ₂) (s1 : ∀ x ∉ L₁, Φ₁ x = 0) (s2 : ∀ x ∉ L₂, Φ₂ x = 0)
    (p : Per (M₁.prod M₂) fun x : V × V' => Φ₁ x.1 * Φ₂ x.2) :
    LatticeQuotientSum (M₁.prod M₂) (fun x : V × V' => Φ₁ x.1 * Φ₂ x.2) = LatticeQuotientSum M₁ Φ₁ * LatticeQuotientSum M₂ Φ₂ := by
  let f : (V × V') →ₗ[oF F] (V ⧸ M₁) × (V' ⧸ M₂) :=
    (M₁.mkQ ∘ₗ LinearMap.fst (oF F) V V').prod (M₂.mkQ ∘ₗ LinearMap.snd (oF F) V V')
  have hs : Function.Surjective f := by
    rintro ⟨z₁, z₂⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z₁
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ z₂
    exact ⟨(a, b), rfl⟩
  have hk : LinearMap.ker f = M₁.prod M₂ := by
    ext x
    rw [LinearMap.mem_ker, show f x = (Submodule.Quotient.mk x.1, Submodule.Quotient.mk x.2) from rfl,
      Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
    rfl
  let E : ((V × V') ⧸ M₁.prod M₂) ≃ (V ⧸ M₁) × (V' ⧸ M₂) :=
    (Submodule.quotEquivOfEq _ _ hk.symm).toEquiv.trans (f.quotKerEquivOfSurjective hs).toEquiv
  have hE : ∀ v : V × V', E (Submodule.Quotient.mk v) = (Submodule.Quotient.mk v.1, Submodule.Quotient.mk v.2) := fun v => rfl
  unfold LatticeQuotientSum
  rw [← finsum_prod_mul (SS_support a1 b1 s1) (SS_support a2 b2 s2), ← finsum_comp_equiv E]
  refine finsum_congr fun x => ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [hE]
  refine (p.out v).trans ?_
  show Φ₁ v.1 * Φ₂ v.2 = Φ₁ (Quotient.out (Submodule.Quotient.mk v.1 : V ⧸ M₁)) * Φ₂ (Quotient.out (Submodule.Quotient.mk v.2 : V' ⧸ M₂))
  rw [p1.out, p2.out]

def bp (B₁ : LinearMap.BilinForm F V) (B₂ : LinearMap.BilinForm F V') : LinearMap.BilinForm F (V × V') :=
  B₁.compl₁₂ (LinearMap.fst F V V') (LinearMap.fst F V V') + B₂.compl₁₂ (LinearMap.snd F V V') (LinearMap.snd F V V')

theorem bp_apply_eq_add (B₁ : LinearMap.BilinForm F V) (B₂ : LinearMap.BilinForm F V') (x y : V × V') :
    bp B₁ B₂ x y = B₁ x.1 y.1 + B₂ x.2 y.2 := by simp [bp]

section
variable {B₁ : LinearMap.BilinForm F V} {B₂ : LinearMap.BilinForm F V'}
variable [FiniteDimensional F V] [FiniteDimensional F V']

theorem IsSymmNondegenerate.bp (h1 : IsSymmNondegenerate B₁) (h2 : IsSymmNondegenerate B₂) : IsSymmNondegenerate (bp B₁ B₂) := by
  constructor
  · intro x y; rw [bp_apply_eq_add, bp_apply_eq_add, h1.sym, h2.sym]
  · intro y h
    refine Prod.ext (h1.nd _ fun x => ?_) (h2.nd _ fun x => ?_)
    · simpa [bp_apply_eq_add] using h (x, 0)
    · simpa [bp_apply_eq_add] using h (0, x)

theorem perp_prod (M₁ : Submodule (oF F) V) (M₂ : Submodule (oF F) V') :
    perp (bf (bp B₁ B₂)) (M₁.prod M₂) = (perp (bf B₁) M₁).prod (perp (bf B₂) M₂) := by
  ext y
  rw [mem_perp, Submodule.mem_prod, mem_perp, mem_perp]
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simpa [bp_apply_eq_add] using h (x, 0) ⟨hx, M₂.zero_mem⟩
    · simpa [bp_apply_eq_add] using h (0, x) ⟨M₁.zero_mem, hx⟩
  · rintro ⟨a, b⟩ x hx
    rw [bp_apply_eq_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a _ hx.1) (b _ hx.2))

theorem vol_prod (M₁ : Submodule (oF F) V) (M₂ : Submodule (oF F) V') :
    vol (bf (bp B₁ B₂)) (M₁.prod M₂) = vol (bf B₁) M₁ * vol (bf B₂) M₂ := by
  unfold vol
  rw [perp_prod, latticeIndex_prod_eq_mul, latticeIndex_prod_eq_mul, ← Real.sqrt_mul (by positivity)]
  congr 1
  push_cast
  rw [mul_div_mul_comm]

theorem schwartzBruhat_prod {Φ₁ : V → ℂ} {Φ₂ : V' → ℂ} (h1 : IsSchwartzBruhat₄ (F := F) Φ₁) (h2 : IsSchwartzBruhat₄ (F := F) Φ₂) :
    IsSchwartzBruhat₄ (F := F) fun x : V × V' => Φ₁ x.1 * Φ₂ x.2 := by
  obtain ⟨M₁, L₁, a1, b1, -, p1, s1⟩ := h1
  obtain ⟨M₂, L₂, a2, b2, -, p2, s2⟩ := h2
  refine schwartz_mk_of_lattice (lat_prod a1 a2) (lat_prod b1 b2) (fun x m hm => ?_) fun x hx => ?_
  · have e1 := p1 x.1 m.1 hm.1
    have e2 := p2 x.2 m.2 hm.2
    simp only [Prod.fst_add, Prod.snd_add, e1, e2]
  · by_cases c : x.1 ∈ L₁
    · have : x.2 ∉ L₂ := fun d => hx ⟨c, d⟩
      simp [s2 _ this]
    · simp [s1 _ c]

theorem latticeIntegral_prod (h1 : IsSymmNondegenerate B₁) (h2 : IsSymmNondegenerate B₂) {Φ₁ : V → ℂ} {Φ₂ : V' → ℂ} (k1 : IsSchwartzBruhat₄ (F := F) Φ₁) (k2 : IsSchwartzBruhat₄ (F := F) Φ₂) :
    sint (bf (bp B₁ B₂)) (fun x : V × V' => Φ₁ x.1 * Φ₂ x.2) = sint (bf B₁) Φ₁ * sint (bf B₂) Φ₂ := by
  have k3 := schwartzBruhat_prod k1 k2
  obtain ⟨M₁, L₁, a1, b1, -, p1, s1⟩ := id k1
  obtain ⟨M₂, L₂, a2, b2, -, p2, s2⟩ := id k2
  have p : Per (M₁.prod M₂) fun x : V × V' => Φ₁ x.1 * Φ₂ x.2 := fun x m hm => by
    have e1 := p1 x.1 m.1 hm.1
    have e2 := p2 x.2 m.2 hm.2
    simp only [Prod.fst_add, Prod.snd_add, e1, e2]
  rw [latticeIntegral_eq_of_lattice (h1.bp h2) (lat_prod a1 a2) k3 p, latticeIntegral_eq_of_lattice h1 a1 k1 p1, latticeIntegral_eq_of_lattice h2 a2 k2 p2, vol_prod,
    SS_prod_lattice a1 a2 b1 b2 p1 p2 s1 s2 p]
  push_cast; ring

theorem four_prod (h1 : IsSymmNondegenerate B₁) (h2 : IsSymmNondegenerate B₂) {ϖ : F} {ψ : AddChar F ℂ} (hψ : HasUnitConductor₂ ϖ ψ) {Φ₁ : V → ℂ} {Φ₂ : V' → ℂ}
    (k1 : IsSchwartzBruhat₄ (F := F) Φ₁) (k2 : IsSchwartzBruhat₄ (F := F) Φ₂) (y : V × V') :
    four (bf (bp B₁ B₂)) ψ (fun x : V × V' => Φ₁ x.1 * Φ₂ x.2) y = four (bf B₁) ψ Φ₁ y.1 * four (bf B₂) ψ Φ₂ y.2 := by
  unfold four
  rw [← latticeIntegral_prod h1 h2 (schwartzBruhat_mul_addChar h1 hψ k1 y.1) (schwartzBruhat_mul_addChar h2 hψ k2 y.2)]
  congr 1; funext x
  simp only [bf, bp_apply_eq_add, AddChar.map_add_eq_mul]
  ring
end

def sl (Φ : V × V' → ℂ) (y : V') : V → ℂ := fun x => Φ (x, y)
def gf (Φ : V × V' → ℂ) (f : V → ℂ) (y : V') : ℂ := if sl Φ y = f then 1 else 0

theorem slice_dec [FiniteDimensional F V] [FiniteDimensional F V'] {Φ : V × V' → ℂ} (h : IsSchwartzBruhat₄ (F := F) Φ) :
    ∃ T : Finset (V → ℂ), (∀ f ∈ T, IsSchwartzBruhat₄ (F := F) f ∧ IsSchwartzBruhat₄ (F := F) (gf Φ f) ∧ ∃ y, f = sl Φ y) ∧
      ∀ x y, Φ (x, y) = ∑ f ∈ T, f x * gf Φ f y := by
  obtain ⟨M, L, a, b, -, p, s⟩ := h
  let i1 : V →ₗ[oF F] V × V' := LinearMap.inl _ _ _
  let i2 : V' →ₗ[oF F] V × V' := LinearMap.inr _ _ _
  have inj1 : Function.Injective i1 := LinearMap.inl_injective
  have inj2 : Function.Injective i2 := LinearMap.inr_injective
  have a1 : Lat (F := F) (M.comap i1) := lat_of_all
    (Submodule.fg_of_fg_map_injective i1 inj1 (fg_le a.1 (Submodule.map_comap_le _ _))) fun x => by
      obtain ⟨r, hr, e⟩ := smul_mem_lat a (i1 x)
      exact ⟨r, hr, by rw [Submodule.mem_comap, map_smul]; exact e⟩
  have a2 : Lat (F := F) (M.comap i2) := lat_of_all
    (Submodule.fg_of_fg_map_injective i2 inj2 (fg_le a.1 (Submodule.map_comap_le _ _))) fun x => by
      obtain ⟨r, hr, e⟩ := smul_mem_lat a (i2 x)
      exact ⟨r, hr, by rw [Submodule.mem_comap, map_smul]; exact e⟩
  have b1 : Lat (F := F) (L.map (LinearMap.fst (oF F) V V')) := lat_of_all (b.1.map _) fun x => by
    obtain ⟨r, hr, e⟩ := smul_mem_lat b (i1 x)
    exact ⟨r, hr, _, e, by simp [i1]⟩
  have b2 : Lat (F := F) (L.map (LinearMap.snd (oF F) V V')) := lat_of_all (b.1.map _) fun x => by
    obtain ⟨r, hr, e⟩ := smul_mem_lat b (i2 x)
    exact ⟨r, hr, _, e, by simp [i2]⟩
  set M₂ := M.comap i2
  set L₂ := L.map (LinearMap.snd (oF F) V V')
  have hsl : ∀ y, ∀ m ∈ M₂, sl Φ (y + m) = sl Φ y := fun y m hm => by
    funext x
    have := p (x, y) (i2 m) hm
    simpa [sl, i2] using this
  have hz : ∀ y, y ∉ L₂ → sl Φ y = 0 := fun y hy => by
    funext x
    exact s _ fun hc => hy ⟨_, hc, rfl⟩
  have hfin : {z : V' ⧸ M₂ | sl Φ (Quotient.out z) ≠ 0}.Finite :=
    (supp_fin a2 b2).subset fun z hz' => by
      by_contra hc
      exact hz' (hz _ hc)
  let T : Finset (V → ℂ) := hfin.toFinset.image fun z => sl Φ (Quotient.out z)
  have hT0 : ∀ f ∈ T, f ≠ 0 := by
    intro f hf
    obtain ⟨z, hz', rfl⟩ := Finset.mem_image.1 hf
    exact (Set.Finite.mem_toFinset hfin).1 hz'
  have hout : ∀ y, sl Φ (Quotient.out (Submodule.Quotient.mk y : V' ⧸ M₂)) = sl Φ y := fun y => by
    have e : (Submodule.Quotient.mk (Quotient.out (Submodule.Quotient.mk y : V' ⧸ M₂)) : V' ⧸ M₂) = Submodule.Quotient.mk y :=
      Quotient.out_eq _
    have hm := (Submodule.Quotient.eq M₂).1 e
    have := hsl y _ hm
    rwa [add_sub_cancel] at this
  have hT : ∀ y, sl Φ y ≠ 0 → sl Φ y ∈ T := fun y hy =>
    Finset.mem_image.2 ⟨Submodule.Quotient.mk y, (Set.Finite.mem_toFinset hfin).2 (by
      show sl Φ (Quotient.out _) ≠ 0
      rw [hout]; exact hy), hout y⟩
  refine ⟨T, fun f hf => ⟨?_, ?_, ?_⟩, fun x y => ?_⟩
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hf
    refine schwartz_mk_of_lattice a1 b1 (fun x m hm => ?_) fun x hx => ?_
    · have := p (x, Quotient.out z) (i1 m) hm
      simpa [sl, i1] using this
    · exact s _ fun hc => hx ⟨_, hc, rfl⟩
  · refine schwartz_mk_of_lattice a2 b2 (fun y m hm => ?_) fun y hy => ?_
    · simp only [gf, hsl y m hm]
    · have : sl Φ y ≠ f := by rw [hz y hy]; exact (hT0 f hf).symm
      simp [gf, this]
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hf
    exact ⟨_, rfl⟩
  · by_cases c : sl Φ y = 0
    · have e : Φ (x, y) = 0 := congrFun c x
      rw [e]
      refine (Finset.sum_eq_zero fun f hf => ?_).symm
      have : sl Φ y ≠ f := by rw [c]; exact (hT0 f hf).symm
      simp [gf, this]
    · rw [Finset.sum_eq_single (sl Φ y)]
      · simp [gf, sl]
      · intro f _ hf
        simp [gf, hf.symm]
      · exact fun hc => absurd (hT y c) hc
end UnitaryTraceFormula.SchwartzProductAlgebras
end
end
section
open UnitaryTraceFormula.Fl Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.SchwartzProductAlgebras
variable {F : Type} [NormedField F] [Gd F]
variable {C : Type} [CommRing C] [Algebra F C] [FiniteDimensional F C]

theorem exists_order : ∃ R : Subalgebra (oF F) C, Lat (F := F) R.toSubmodule := by
  let e := Module.finBasis F C
  have hE := isLattice_span_basis e
  set E := Sp (F := F) (Set.range e)
  have fg2 : (Sp (F := F) (Set.range fun p : Fin (finrank F C) × Fin (finrank F C) => e p.1 * e p.2)).FG :=
    Submodule.fg_span (Set.finite_range _)
  obtain ⟨r, hr, hb⟩ := lat_bound (lat_sup hE fg2) hE
  let S : Set C := insert 1 (Set.range fun i => r • e i)
  let R : Submodule (oF F) C := Sp S
  have hrE : ∀ x ∈ E, r • x ∈ R := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i, rfl⟩ := h
      exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact R.add_mem hx hy
    | smul c x _ hx => rw [smul_comm]; exact R.smul_mem _ hx
  have h1 : (1 : C) ∈ R := Submodule.subset_span (Or.inl rfl)
  have hSS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ R := by
    rintro a (rfl | ⟨i, rfl⟩) b (rfl | ⟨j, rfl⟩)
    · simpa using h1
    · rw [one_mul]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    · rw [mul_one]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
    · have : (r • e i) * (r • e j) = r • (r • (e i * e j)) := by
        rw [smul_mul_smul_comm, smul_smul]
      simp only [this]
      exact hrE _ (hb _ (Submodule.mem_sup_right (Submodule.subset_span ⟨(i, j), rfl⟩)))
  have hSR : ∀ a ∈ S, ∀ y ∈ R, a * y ∈ R := fun a ha y hy => by
    induction hy using Submodule.span_induction with
    | mem y h => exact hSS a ha y h
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact R.add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact R.smul_mem _ hx
  have hRR : ∀ x y, x ∈ R → y ∈ R → x * y ∈ R := fun x y hx hy => by
    induction hx using Submodule.span_induction with
    | mem x h => exact hSR x h y hy
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact R.add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact R.smul_mem _ ha
  refine ⟨Submodule.toSubalgebra R h1 hRR, ?_⟩
  rw [Submodule.toSubalgebra_toSubmodule]
  refine lat_of_all (Submodule.fg_span (Set.Finite.insert _ (Set.finite_range _))) fun x => ?_
  obtain ⟨s, hs, h2⟩ := smul_mem_lat hE x
  exact ⟨r * s, mul_ne_zero hr hs, by rw [mul_smul]; exact hrE _ h2⟩

theorem fin_cl (R : Subalgebra (oF F) C) (hR : Lat (F := F) R.toSubmodule) {L₁ L₂ : Submodule (oF F) C}
    (hL₁ : Lat (F := F) L₁) (hL₂ : Lat (F := F) L₂) {I : Type} (τ : I → Cˣ) (h1 : ∀ i, (τ i : C) ∈ L₁)
    (h2 : ∀ i, (((τ i)⁻¹ : Cˣ) : C) ∈ L₂)
    (hinj : ∀ i j (u : Cˣ), τ i = τ j * u → (u : C) ∈ R → ((u⁻¹ : Cˣ) : C) ∈ R → i = j) : Finite I := by
  obtain ⟨r₁, hr₁, b1⟩ := lat_bound hL₁ hR
  obtain ⟨r₂, hr₂, b2⟩ := lat_bound hL₂ hR
  have hr₁F : (r₁ : F) ≠ 0 := fun e => hr₁ (Subtype.ext e)
  set Rm := R.toSubmodule
  let d : oF F := r₁ * r₂
  have hd : d ≠ 0 := mul_ne_zero hr₁ hr₂
  let D : Submodule (oF F) C := Rm.map (d • (LinearMap.id : C →ₗ[oF F] C))
  have hD : Lat (F := F) D := lat_of_all (hR.1.map _) fun x => by
    obtain ⟨r, hr, h⟩ := smul_mem_lat hR x
    exact ⟨d * r, mul_ne_zero hd hr, ⟨_, h, by simp only [LinearMap.smul_apply, LinearMap.id_apply, mul_smul]⟩⟩
  haveI := finite_latticeQuotient hR hD
  let P : I → Set C := fun i => {y | ∃ x ∈ R, y = r₁ • ((τ i : C) * x)}
  have hPR : ∀ i, ∀ y ∈ P i, y ∈ Rm := by
    rintro i _ ⟨x, hx, rfl⟩
    rw [← smul_mul_assoc]
    exact R.mul_mem (b1 _ (h1 i)) hx
  have hPadd : ∀ i, ∀ y ∈ P i, ∀ z ∈ P i, y + z ∈ P i := by
    rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x + y, R.add_mem hx hy, by rw [mul_add, smul_add]⟩
  have hDP : ∀ i, ∀ y ∈ D, y ∈ P i := by
    rintro i _ ⟨x, hx, rfl⟩
    refine ⟨(r₂ • (((τ i)⁻¹ : Cˣ) : C)) * x, R.mul_mem (b2 _ (h2 i)) hx, ?_⟩
    have e : ((τ i : C)) * (((τ i)⁻¹ : Cˣ) : C) = 1 := Units.mul_inv _
    have : (τ i : C) * ((r₂ • (((τ i)⁻¹ : Cˣ) : C)) * x) = r₂ • x := by
      rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, e, one_mul]
    rw [this, smul_smul]
    simp [d]
  let Q := Rm ⧸ D.comap Rm.subtype
  let c : I → Set Q := fun i => (fun y : Rm => (Submodule.Quotient.mk y : Q)) '' {y | (y : C) ∈ P i}
  have sub : ∀ i j, c i = c j → P i ⊆ P j := by
    intro i j hc y hy
    have hy' : (Submodule.Quotient.mk (⟨y, hPR i y hy⟩ : Rm) : Q) ∈ c j := by
      rw [← hc]; exact ⟨_, hy, rfl⟩
    obtain ⟨y', hy1, hy2⟩ := hy'
    have h3 := (Submodule.Quotient.eq _).1 hy2
    have h4 : (y' : C) - y ∈ D := h3
    have h5 : y - y' ∈ D := by
      have := D.neg_mem h4
      simpa using this
    have := hPadd j _ (hDP j _ h5) _ hy1
    simpa using this
  have key : ∀ i j, P i ⊆ P j → ∃ x ∈ R, (τ i : C) = (τ j : C) * x := by
    intro i j hs
    obtain ⟨x, hx, e⟩ := hs (show r₁ • (τ i : C) ∈ P i from ⟨1, R.one_mem, by simp⟩)
    refine ⟨x, hx, ?_⟩
    have e' : (r₁ : F) • (τ i : C) = (r₁ : F) • ((τ j : C) * x) := e
    exact smul_right_injective C hr₁F e'
  refine Finite.of_injective c fun i j hc => ?_
  obtain ⟨x, hx, e1⟩ := key i j (sub i j hc)
  obtain ⟨y, hy, e2⟩ := key j i (sub j i hc.symm)
  refine hinj i j ((τ j)⁻¹ * τ i) (by simp) ?_ ?_
  · have : (((τ j)⁻¹ * τ i : Cˣ) : C) = x := by
      rw [Units.val_mul, e1, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]; exact hx
  · have : ((((τ j)⁻¹ * τ i)⁻¹ : Cˣ) : C) = y := by
      rw [mul_inv_rev, inv_inv, Units.val_mul, e2, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]; exact hy

theorem int_of_mem (R : Subalgebra (oF F) C) (hR : Lat (F := F) R.toSubmodule) {x : C} (hx : x ∈ R) : IsIntegral (oF F) x :=
  IsIntegral.of_mem_of_fg R hR.1 x hx

theorem repr_mem {n : ℕ} (e : Basis (Fin n) F C) {y : C} (hy : y ∈ Sp (F := F) (Set.range e)) (i : Fin n) : e.repr y i ∈ oF F := by
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨j, rfl⟩ := h
    simp only [Basis.repr_self]
    by_cases c : j = i
    · subst c; simp [one_mem]
    · simp [Finsupp.single_apply, c, zero_mem]
  | zero => simp [zero_mem]
  | add x y _ _ hx hy => simp only [map_add, Finsupp.add_apply]; exact add_mem hx hy
  | smul c x _ hx =>
    have : e.repr (c • x) i = (c : F) * e.repr x i := by
      change e.repr ((c : F) • x) i = _
      simp
    rw [this]; exact mul_mem c.2 hx

theorem stable_basis {x : C} (hx : IsIntegral (oF F) x) :
    ∃ (n : ℕ) (e : Basis (Fin n) F C), ∀ i j, Algebra.leftMulMatrix e x i j ∈ oF F := by
  let e0 := Module.finBasis F C
  have hE := isLattice_span_basis e0
  set E := Sp (F := F) (Set.range e0)
  let S := Algebra.adjoin (oF F) {x}
  let L : Submodule (oF F) C := S.toSubmodule * E
  have hEL : E ≤ L := fun y hy => by
    have := Submodule.mul_mem_mul (M := S.toSubmodule) (N := E) (S.one_mem) hy
    simpa using this
  have hL : Lat (F := F) L := lat_of_all (hx.fg_adjoin_singleton.mul hE.1) fun y => by
    obtain ⟨r, hr, h⟩ := smul_mem_lat hE y
    exact ⟨r, hr, hEL h⟩
  have hxL : ∀ z ∈ L, x * z ∈ L := fun z hz => by
    induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem s hs t ht =>
      rw [← mul_assoc]
      exact Submodule.mul_mem_mul (S.mul_mem (Algebra.subset_adjoin rfl) hs) ht
    | add a _ b _ ha hb => rw [mul_add]; exact L.add_mem ha hb
  obtain ⟨n, e, -, -, he, -⟩ := adapted hL hL le_rfl
  refine ⟨n, e, fun i j => ?_⟩
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  exact repr_mem e (he ▸ hxL _ (he ▸ Submodule.subset_span ⟨j, rfl⟩)) i

theorem norm_int {x : C} (hx : IsIntegral (oF F) x) : ‖Algebra.norm F x‖ ≤ 1 := by
  obtain ⟨n, e, h⟩ := stable_basis hx
  rw [← mem_integers_iff_norm_le_one₁₇, Algebra.norm_eq_matrix_det e, Matrix.det_apply']
  refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)

theorem trace_int {x : C} (hx : IsIntegral (oF F) x) : ‖Algebra.trace F C x‖ ≤ 1 := by
  obtain ⟨n, e, h⟩ := stable_basis hx
  rw [← mem_integers_iff_norm_le_one₁₇, Algebra.trace_eq_matrix_trace e]
  exact sum_mem fun i _ => h _ _

theorem unit_norm {t : Cˣ} (h1 : IsIntegral (oF F) (t : C)) (h2 : IsIntegral (oF F) ((t⁻¹ : Cˣ) : C)) :
    ‖Algebra.norm F (t : C)‖ = 1 := by
  have a := norm_int h1
  have b := norm_int h2
  have e : Algebra.norm F (t : C) * Algebra.norm F ((t⁻¹ : Cˣ) : C) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have e2 := congrArg norm e
  rw [norm_mul, norm_one] at e2
  nlinarith [norm_nonneg (Algebra.norm F (t : C)), norm_nonneg (Algebra.norm F ((t⁻¹ : Cˣ) : C))]

theorem integralUnits_norm {u : Cˣ} (hu : u ∈ OAu (F := F) C) : ‖Algebra.norm F (u : C)‖ = 1 := by
  induction hu using Subgroup.closure_induction with
  | mem x hx => exact unit_norm hx.1 hx.2
  | one => simp
  | mul x y _ _ hx hy => rw [Units.val_mul, map_mul, norm_mul, hx, hy, one_mul]
  | inv x _ hx =>
    have e : Algebra.norm F (x : C) * Algebra.norm F ((x⁻¹ : Cˣ) : C) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have e2 := congrArg norm e
    rw [norm_mul, norm_one, hx, one_mul] at e2
    exact e2

theorem integralUnits_of_mem (R : Subalgebra (oF F) C) (hR : Lat (F := F) R.toSubmodule) {u : Cˣ} (h1 : (u : C) ∈ R)
    (h2 : ((u⁻¹ : Cˣ) : C) ∈ R) : u ∈ OAu (F := F) C :=
  Subgroup.subset_closure ⟨int_of_mem R hR h1, int_of_mem R hR h2⟩

section
variable {q : ℕ} {ϖ : F}

theorem norm_algebraNorm_eq_zpow_normValuation (h : LF F q ϖ) (t : Cˣ) : ‖Algebra.norm F (t : C)‖ = ‖ϖ‖ ^ algebraNormValuation ϖ t := by
  have h0 : Algebra.norm F (t : C) ≠ 0 := ((t.isUnit).map (Algebra.norm F)).ne_zero
  exact Classical.epsilon_spec (p := fun m : ℤ => ‖Algebra.norm F (t : C)‖ = ‖ϖ‖ ^ m) (val h h0)

theorem zpow_inj (h : LF F q ϖ) {m n : ℤ} (e : ‖ϖ‖ ^ m = ‖ϖ‖ ^ n) : m = n :=
  zpow_right_injective₀ (norm_pos_iff.2 h.ne) h.lt.ne e

theorem normValuation_eq_of_norm_eq (h : LF F q ϖ) (t : Cˣ) {m : ℤ} (hm : ‖Algebra.norm F (t : C)‖ = ‖ϖ‖ ^ m) : algebraNormValuation ϖ t = m :=
  zpow_inj h ((norm_algebraNorm_eq_zpow_normValuation h t).symm.trans hm)

theorem normValuation_mul (h : LF F q ϖ) (s t : Cˣ) : algebraNormValuation ϖ (s * t) = algebraNormValuation ϖ s + algebraNormValuation ϖ t := by
  apply normValuation_eq_of_norm_eq h
  rw [Units.val_mul, map_mul, norm_mul, norm_algebraNorm_eq_zpow_normValuation h, norm_algebraNorm_eq_zpow_normValuation h, zpow_add₀ (norm_pos_iff.2 h.ne).ne']

theorem normValuation_OAu (h : LF F q ϖ) {u : Cˣ} (hu : u ∈ OAu (F := F) C) : algebraNormValuation ϖ u = 0 :=
  normValuation_eq_of_norm_eq h u (by rw [integralUnits_norm hu, zpow_zero])
end

section
variable {G G₁ G₂ : Type} [Group G] [Group G₁] [Group G₂]

def CosetSum₃ (H : Subgroup G) (s : G → ℂ) : ℂ := ∑ᶠ t : G ⧸ H, s (Quotient.out (s := QuotientGroup.leftRel _) t)

def IsRightInvariantUnder₅ (H : Subgroup G) (s : G → ℂ) : Prop := ∀ g, ∀ u ∈ H, s (g * u) = s g

theorem IsRightInvariantUnder₅.out {H : Subgroup G} {s : G → ℂ} (h : IsRightInvariantUnder₅ H s) (g : G) :
    s (Quotient.out (s := QuotientGroup.leftRel _) (g : G ⧸ H)) = s g := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul H g
  have : Quotient.out (s := QuotientGroup.leftRel _) (g : G ⧸ H) = g * u := hu
  rw [this, h g _ u.2]

theorem quot_prod (u : G ≃* G₁ × G₂) (H : Subgroup G) (H₁ : Subgroup G₁) (H₂ : Subgroup G₂)
    (hu : ∀ g, g ∈ H ↔ (u g).1 ∈ H₁ ∧ (u g).2 ∈ H₂) :
    ∃ E : (G ⧸ H) ≃ (G₁ ⧸ H₁) × (G₂ ⧸ H₂), ∀ g : G, E (g : G ⧸ H) = (((u g).1 : G₁ ⧸ H₁), ((u g).2 : G₂ ⧸ H₂)) := by
  let f : G ⧸ H → (G₁ ⧸ H₁) × (G₂ ⧸ H₂) := Quotient.lift (fun g => (((u g).1 : G₁ ⧸ H₁), ((u g).2 : G₂ ⧸ H₂))) (by
    intro a b hab
    have h1 : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.1 hab
    have h2 := (hu _).1 h1
    simp only [map_mul, map_inv, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv] at h2
    exact Prod.ext (QuotientGroup.eq.2 h2.1) (QuotientGroup.eq.2 h2.2))
  have fb : Function.Bijective f := by
    constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      have e1 : (((u a).1 : G₁ ⧸ H₁), ((u a).2 : G₂ ⧸ H₂)) = (((u b).1 : G₁ ⧸ H₁), ((u b).2 : G₂ ⧸ H₂)) := hxy
      have e2 := QuotientGroup.eq.1 (congrArg Prod.fst e1)
      have e3 := QuotientGroup.eq.1 (congrArg Prod.snd e1)
      refine QuotientGroup.eq.2 ((hu _).2 ?_)
      simp only [map_mul, map_inv, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv]
      exact ⟨e2, e3⟩
    · rintro ⟨x, y⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      refine ⟨((u.symm (a, b) : G) : G ⧸ H), ?_⟩
      show (((u (u.symm (a, b))).1 : G₁ ⧸ H₁), ((u (u.symm (a, b))).2 : G₂ ⧸ H₂)) = _
      simp
  exact ⟨Equiv.ofBijective f fb, fun g => rfl⟩

theorem QS_prod_of_eq_mul (u : G ≃* G₁ × G₂) {H : Subgroup G} {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
    (hu : ∀ g, g ∈ H ↔ (u g).1 ∈ H₁ ∧ (u g).2 ∈ H₂) {s : G → ℂ} {s₁ : G₁ → ℂ} {s₂ : G₂ → ℂ}
    (r₁ : IsRightInvariantUnder₅ H₁ s₁) (r₂ : IsRightInvariantUnder₅ H₂ s₂) (hs : ∀ g, s g = s₁ (u g).1 * s₂ (u g).2)
    (f₁ : (Function.support fun t : G₁ ⧸ H₁ => s₁ (Quotient.out (s := QuotientGroup.leftRel _) t)).Finite)
    (f₂ : (Function.support fun t : G₂ ⧸ H₂ => s₂ (Quotient.out (s := QuotientGroup.leftRel _) t)).Finite) :
    CosetSum₃ H s = CosetSum₃ H₁ s₁ * CosetSum₃ H₂ s₂ := by
  have rs : IsRightInvariantUnder₅ H s := fun g v hv => by
    have := (hu v).1 hv
    rw [hs, hs, map_mul]
    simp only [Prod.fst_mul, Prod.snd_mul]
    rw [r₁ _ _ this.1, r₂ _ _ this.2]
  obtain ⟨E, hE⟩ := quot_prod u H H₁ H₂ hu
  unfold CosetSum₃
  rw [← finsum_prod_mul f₁ f₂, ← finsum_comp_equiv E]
  refine finsum_congr fun x => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [hE, rs.out, hs]
  show _ = s₁ (Quotient.out (s := QuotientGroup.leftRel _) (((u g).1 : G₁) : G₁ ⧸ H₁)) *
    s₂ (Quotient.out (s := QuotientGroup.leftRel _) (((u g).2 : G₂) : G₂ ⧸ H₂))
  rw [r₁.out, r₂.out]

theorem QS_finset_sum {H : Subgroup G} {ι : Type} (T : Finset ι) (c : ι → ℂ) (s : ι → G → ℂ)
    (hf : ∀ i ∈ T, (Function.support fun t : G ⧸ H => s i (Quotient.out (s := QuotientGroup.leftRel _) t)).Finite) :
    CosetSum₃ H (fun g => ∑ i ∈ T, c i * s i g) = ∑ i ∈ T, c i * CosetSum₃ H (s i) := by
  unfold CosetSum₃
  rw [finsum_sum_comm]
  · exact Finset.sum_congr rfl fun i _ => (mul_finsum _ _).symm
  · intro i hi
    exact (hf i hi).subset fun t ht => fun e => ht (by simp [e])
end
end UnitaryTraceFormula.SchwartzProductAlgebras
end
end
section
open UnitaryTraceFormula.Fl Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.SchwartzProductAlgebras
variable {F : Type} [NormedField F] [Gd F]
variable {V V' : Type} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']

theorem isSymmNondegenerate_form {β : V → V → F} (hb : LatticeVolumeRatio.Good β) : IsSymmNondegenerate hb.form := by
  refine ⟨hb.symm, fun y h => ?_⟩
  by_contra hy
  obtain ⟨x, hx⟩ := hb.nd y hy
  exact hx (h x)

theorem bf_form_eq_self {β : V → V → F} (hb : LatticeVolumeRatio.Good β) : bf hb.form = β := rfl

theorem lat_fst {L : Submodule (oF F) (V × V')} (hL : Lat (F := F) L) : Lat (F := F) (L.map (LinearMap.fst (oF F) V V')) :=
  lat_of_all (hL.1.map _) fun x => by
    obtain ⟨r, hr, e⟩ := smul_mem_lat hL (x, (0 : V'))
    exact ⟨r, hr, _, e, by simp⟩

theorem lat_snd {L : Submodule (oF F) (V × V')} (hL : Lat (F := F) L) : Lat (F := F) (L.map (LinearMap.snd (oF F) V V')) :=
  lat_of_all (hL.1.map _) fun x => by
    obtain ⟨r, hr, e⟩ := smul_mem_lat hL ((0 : V), x)
    exact ⟨r, hr, _, e, by simp⟩

variable {C : Type} [CommRing C] [Algebra F C]

def unitMulLinearEquiv (c : Cˣ) : C ≃ₗ[F] C where
  toFun x := c * x
  invFun x := ((c⁻¹ : Cˣ) : C) * x
  map_add' := mul_add _
  map_smul' r x := by simp
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem unitMulLinearEquiv_apply (c : Cˣ) (x : C) : unitMulLinearEquiv (F := F) c x = c * x := rfl

theorem mem_map_unitMulLinearEquiv {c : Cˣ} {L : Submodule (oF F) C} {x : C} (h : (c : C) * x ∈ L) :
    x ∈ mp (unitMulLinearEquiv (F := F) c⁻¹).toLinearMap L := ⟨_, h, by simp [unitMulLinearEquiv]⟩

section sGL
variable [FiniteDimensional F C]

def sG (ϖ : F) (Φ : C × C → ℂ) (c : C) (g : Cˣ) : ℂ := (-1 : ℂ) ^ algebraNormValuation ϖ g * Φ ((g : C), c * ((g⁻¹ : Cˣ) : C))

theorem linearOrbitalIntegral_eq_cosetSum (ϖ : F) (Φ : C × C → ℂ) (c : C) : GeneralLinearOrbitalIntegral ϖ Φ c = CosetSum₃ (OAu (F := F) C) (sG ϖ Φ c) := rfl

theorem fin_gl (ϖ : F) {Φ : C × C → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) (c : Cˣ) :
    (Function.support fun t : Cˣ ⧸ OAu (F := F) C => sG ϖ Φ c (Quotient.out (s := QuotientGroup.leftRel _) t)).Finite := by
  obtain ⟨M, L, a, b, -, p, s⟩ := hS
  obtain ⟨R, hR⟩ := exists_order (F := F) (C := C)
  have l1 := lat_fst b
  have l2 := lat_map (unitMulLinearEquiv (F := F) c⁻¹) (lat_snd b)
  let I := Function.support fun t : Cˣ ⧸ OAu (F := F) C => sG ϖ Φ c (Quotient.out (s := QuotientGroup.leftRel _) t)
  let τ : I → Cˣ := fun i => Quotient.out (s := QuotientGroup.leftRel _) i.1
  have hL : ∀ i : I, (((τ i : Cˣ) : C), (c : C) * (((τ i)⁻¹ : Cˣ) : C)) ∈ L := by
    intro i
    by_contra hc
    apply i.2
    show (-1 : ℂ) ^ _ * _ = 0
    rw [s _ hc, mul_zero]
  have : Finite I := fin_cl R hR l1 l2 τ (fun i => ⟨_, hL i, rfl⟩) (fun i => mem_map_unitMulLinearEquiv ⟨_, hL i, rfl⟩) (by
    intro i j u hij h1 h2
    have hu := integralUnits_of_mem R hR h1 h2
    apply Subtype.ext
    have e1 : ((τ i : Cˣ) : Cˣ ⧸ OAu (F := F) C) = i.1 := QuotientGroup.out_eq' _
    have e2 : ((τ j : Cˣ) : Cˣ ⧸ OAu (F := F) C) = j.1 := QuotientGroup.out_eq' _
    rw [← e1, ← e2, hij]
    exact QuotientGroup.mk_mul_of_mem _ hu)
  exact Set.toFinite _

theorem linearOrbitalIntegral_sum (ϖ : F) {ι : Type} (T : Finset ι) (k : ι → ℂ) (Φ : ι → C × C → ℂ) (h : ∀ i ∈ T, IsSchwartzBruhat₄ (F := F) (Φ i)) (c : Cˣ) :
    GeneralLinearOrbitalIntegral ϖ (fun x => ∑ i ∈ T, k i * Φ i x) c = ∑ i ∈ T, k i * GeneralLinearOrbitalIntegral ϖ (Φ i) c := by
  simp only [linearOrbitalIntegral_eq_cosetSum]
  rw [← QS_finset_sum T k _ fun i hi => fin_gl ϖ (h i hi) c]
  congr 1; funext g
  simp only [sG, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem RI_of_invGL {q : ℕ} {ϖ : F} (h : LF F q ϖ) {Φ : C × C → ℂ} (hi : IsIntegralUnitInvariant (F := F) Φ) (c : C) :
    IsRightInvariantUnder₅ (OAu (F := F) C) (sG ϖ Φ c) := by
  intro g u hu
  unfold sG
  rw [normValuation_mul h, normValuation_OAu h hu, add_zero]
  have := hi u hu g (c * ((g⁻¹ : Cˣ) : C))
  have e : (((g * u : Cˣ) : C), c * (((g * u)⁻¹ : Cˣ) : C)) = ((u : C) * g, ((u⁻¹ : Cˣ) : C) * (c * ((g⁻¹ : Cˣ) : C))) := by
    refine Prod.ext ?_ ?_
    · show ((g * u : Cˣ) : C) = (u : C) * g
      rw [Units.val_mul, mul_comm]
    · show c * (((g * u)⁻¹ : Cˣ) : C) = _
      rw [mul_inv_rev, Units.val_mul]; ring
  rw [e, this]
end sGL

section U
variable {a b : F} {A : Type} [CommRing A] [Algebra F A]

def conjLinearEquiv (a b : F) (A : Type) [CommRing A] [Algebra F A] : QuadraticBaseChange₂ a b A ≃ₗ[F] QuadraticBaseChange₂ a b A where
  toFun := star
  invFun := star
  map_add' := star_add
  map_smul' r z := by
    ext
    · simp [QuadraticAlgebra.re_star, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_add]
    · simp [QuadraticAlgebra.im_star, QuadraticAlgebra.im_smul]
  left_inv := star_star
  right_inv := star_star

def sU (Φ : QuadraticBaseChange₂ a b A → ℂ) (w : QuadraticBaseChange₂ a b A) (g : TT a b A) : ℂ := Φ (((g : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * w)

theorem unitaryOrbitalIntegral_eq_cosetSum (Φ : QuadraticBaseChange₂ a b A → ℂ) (w : QuadraticBaseChange₂ a b A) : UnitaryTorusOrbitalIntegral Φ w = CosetSum₃ ((T0 a b A).subgroupOf (TT a b A)) (sU Φ w) := rfl

theorem unit_star {t : (QuadraticBaseChange₂ a b A)ˣ} (h : star (t : QuadraticBaseChange₂ a b A) * t = 1) :
    star ((t⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * ((t⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = 1 := by
  have e : (t : QuadraticBaseChange₂ a b A) * ((t⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = 1 := Units.mul_inv _
  have hs : star (t : QuadraticBaseChange₂ a b A) = ((t⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) := by
    calc star (t : QuadraticBaseChange₂ a b A) = star (t : QuadraticBaseChange₂ a b A) * ((t : QuadraticBaseChange₂ a b A) * ((t⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A)) := by rw [e, mul_one]
      _ = _ := by rw [← mul_assoc, h, one_mul]
  rw [← hs, star_star, hs]; exact e

theorem tt_star {g : (QuadraticBaseChange₂ a b A)ˣ} (hg : g ∈ TT a b A) : star (g : QuadraticBaseChange₂ a b A) * g = 1 := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => simp
  | mul x y _ _ hx hy =>
    rw [Units.val_mul, star_mul]
    calc _ = (star (x : QuadraticBaseChange₂ a b A) * x) * (star (y : QuadraticBaseChange₂ a b A) * y) := by ring
      _ = 1 := by rw [hx, hy, one_mul]
  | inv x _ hx => exact unit_star hx

theorem t0_le : T0 a b A ≤ TT a b A :=
  (Subgroup.closure_le _).2 fun t ht => Subgroup.subset_closure ht.1

theorem fin_u [FiniteDimensional F (QuadraticBaseChange₂ a b A)] {Φ : QuadraticBaseChange₂ a b A → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) (w : (QuadraticBaseChange₂ a b A)ˣ) :
    (Function.support fun t : TT a b A ⧸ (T0 a b A).subgroupOf (TT a b A) =>
      sU Φ (w : QuadraticBaseChange₂ a b A) (Quotient.out (s := QuotientGroup.leftRel _) t)).Finite := by
  obtain ⟨M, L, -, hb, -, p, s⟩ := hS
  obtain ⟨R, hR⟩ := exists_order (F := F) (C := QuadraticBaseChange₂ a b A)
  have l1 := lat_map (unitMulLinearEquiv (F := F) w⁻¹) hb
  have l2 := lat_map (conjLinearEquiv a b A) l1
  let I := Function.support fun t : TT a b A ⧸ (T0 a b A).subgroupOf (TT a b A) =>
      sU Φ (w : QuadraticBaseChange₂ a b A) (Quotient.out (s := QuotientGroup.leftRel _) t)
  let σ : I → TT a b A := fun i => Quotient.out (s := QuotientGroup.leftRel _) i.1
  let τ : I → (QuadraticBaseChange₂ a b A)ˣ := fun i => (σ i : (QuadraticBaseChange₂ a b A)ˣ)
  have hL : ∀ i : I, (w : QuadraticBaseChange₂ a b A) * (τ i : QuadraticBaseChange₂ a b A) ∈ L := by
    intro i
    by_contra hc
    apply i.2
    show Φ _ = 0
    apply s
    rwa [mul_comm] at hc
  have hi : ∀ i, (((τ i)⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = star (τ i : QuadraticBaseChange₂ a b A) := fun i =>
    Units.inv_eq_of_mul_eq_one_left (tt_star (σ i).2)
  have : Finite I := fin_cl R hR l1 l2 τ (fun i => mem_map_unitMulLinearEquiv (hL i)) (fun i => by
    rw [hi]; exact ⟨_, mem_map_unitMulLinearEquiv (hL i), rfl⟩) (by
    intro i j u hij h1 h2
    have hu : u = (τ j)⁻¹ * τ i := by rw [hij]; simp
    have hut : u ∈ TT a b A := by
      rw [hu]; exact mul_mem (inv_mem (σ j).2) (σ i).2
    have hu0 : u ∈ T0 a b A := Subgroup.subset_closure ⟨tt_star hut, int_of_mem R hR h1⟩
    apply Subtype.ext
    have e1 : ((σ i : TT a b A) : TT a b A ⧸ (T0 a b A).subgroupOf (TT a b A)) = i.1 := QuotientGroup.out_eq' _
    have e2 : ((σ j : TT a b A) : TT a b A ⧸ (T0 a b A).subgroupOf (TT a b A)) = j.1 := QuotientGroup.out_eq' _
    have e3 : σ i = σ j * ⟨u, hut⟩ := Subtype.ext hij
    rw [← e1, ← e2, e3]
    exact QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_subgroupOf.2 hu0))
  exact Set.toFinite _

theorem unitaryOrbitalIntegral_sum [FiniteDimensional F (QuadraticBaseChange₂ a b A)] {ι : Type} (T : Finset ι) (k : ι → ℂ) (Φ : ι → QuadraticBaseChange₂ a b A → ℂ)
    (h : ∀ i ∈ T, IsSchwartzBruhat₄ (F := F) (Φ i)) (w : (QuadraticBaseChange₂ a b A)ˣ) :
    UnitaryTorusOrbitalIntegral (fun x => ∑ i ∈ T, k i * Φ i x) (w : QuadraticBaseChange₂ a b A) = ∑ i ∈ T, k i * UnitaryTorusOrbitalIntegral (Φ i) (w : QuadraticBaseChange₂ a b A) := by
  simp only [unitaryOrbitalIntegral_eq_cosetSum]
  rw [← QS_finset_sum T k _ fun i hi => fin_u (h i hi) w]
  rfl

theorem RI_of_invU {Φ : QuadraticBaseChange₂ a b A → ℂ} (hi : IsCompactTorusInvariant (F := F) Φ) (w : QuadraticBaseChange₂ a b A) :
    IsRightInvariantUnder₅ ((T0 a b A).subgroupOf (TT a b A)) (sU Φ w) := by
  intro g u hu
  unfold sU
  have := hi _ (Subgroup.mem_subgroupOf.1 hu) ((g : (QuadraticBaseChange₂ a b A)ˣ) * w)
  rw [← this]
  congr 1
  simp only [Subgroup.coe_mul, Units.val_mul]
  ring

variable {ϖ : F} {ψ : AddChar F ℂ} {lam : A →ₗ[F] F}

theorem inv_four_gl [FiniteDimensional F A] (hb : LatticeVolumeRatio.Good (splitPairing lam)) (hψ : HasUnitConductor₂ ϖ ψ) {Ψ : A × A → ℂ}
    (hS : IsSchwartzBruhat₄ (F := F) Ψ) (hi : IsIntegralUnitInvariant (F := F) Ψ) : IsIntegralUnitInvariant (F := F) (four (splitPairing lam) ψ Ψ) := by
  intro t ht x y
  let g : (A × A) ≃ₗ[F] (A × A) := (unitMulLinearEquiv (F := F) t).prodCongr (unitMulLinearEquiv (F := F) t⁻¹)
  have hB : ∀ p p', hb.form (g p) (g p') = hb.form p p' := by
    intro p p'
    show splitPairing lam (g p) (g p') = splitPairing lam p p'
    unfold splitPairing
    congr 1
    have e : (t : A) * ((t⁻¹ : Aˣ) : A) = 1 := Units.mul_inv _
    show ((t : A) * p.1) * (((t⁻¹ : Aˣ) : A) * p'.2) + ((t : A) * p'.1) * (((t⁻¹ : Aˣ) : A) * p.2) = _
    linear_combination (p.1 * p'.2 + p'.1 * p.2) * e
  have := four_map (B := hb.form) (B' := hb.form) g hB (isSymmNondegenerate_form hb) (isSymmNondegenerate_form hb) hψ hS (x, y)
  rw [bf_form_eq_self] at this
  have e : (fun z => Ψ (g z)) = Ψ := by
    funext z
    exact hi t ht z.1 z.2
  rw [e] at this
  exact this

theorem inv_four_u [FiniteDimensional F (QuadraticBaseChange₂ a b A)] {h : A} (hb : LatticeVolumeRatio.Good (bU (a := a) (b := b) lam h)) (hψ : HasUnitConductor₂ ϖ ψ)
    {φ : QuadraticBaseChange₂ a b A → ℂ} (hS : IsSchwartzBruhat₄ (F := F) φ) (hi : IsCompactTorusInvariant (F := F) φ) : IsCompactTorusInvariant (F := F) (four (bU lam h) ψ φ) := by
  intro t ht w
  let g : (QuadraticBaseChange₂ a b A) ≃ₗ[F] (QuadraticBaseChange₂ a b A) := unitMulLinearEquiv (F := F) t
  have hB : ∀ x y, hb.form (g x) (g y) = hb.form x y := by
    intro x y
    show bU lam h (g x) (g y) = bU lam h x y
    unfold bU
    have e := tt_star (t0_le ht)
    have : (⟨h, 0⟩ : QuadraticBaseChange₂ a b A) * star (g x) * (g y) = (⟨h, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y := by
      show (⟨h, 0⟩ : QuadraticBaseChange₂ a b A) * star ((t : QuadraticBaseChange₂ a b A) * x) * ((t : QuadraticBaseChange₂ a b A) * y) = _
      rw [star_mul]
      linear_combination ((⟨h, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y) * e
    rw [this]
  have := four_map (B := hb.form) (B' := hb.form) g hB (isSymmNondegenerate_form hb) (isSymmNondegenerate_form hb) hψ hS w
  rw [bf_form_eq_self] at this
  have e : (fun z => φ (g z)) = φ := by
    funext z
    exact hi t ht z
  rw [e] at this
  exact this
end U
end UnitaryTraceFormula.SchwartzProductAlgebras
end
end
section
open UnitaryTraceFormula.Fl Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.SchwartzProductAlgebras
section grp
variable {G G₁ G₂ : Type} [Group G] [Group G₁] [Group G₂]

theorem mem_closure_iff_fst_and_snd_mem_closure (u : G ≃* G₁ × G₂) {S : Set G} {S₁ : Set G₁} {S₂ : Set G₂}
    (h : ∀ t ∈ S, (u t).1 ∈ S₁ ∧ (u t).2 ∈ S₂) (h1 : ∀ s ∈ S₁, u.symm (s, 1) ∈ S) (h2 : ∀ s ∈ S₂, u.symm (1, s) ∈ S) (g : G) :
    g ∈ Subgroup.closure S ↔ (u g).1 ∈ Subgroup.closure S₁ ∧ (u g).2 ∈ Subgroup.closure S₂ := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact ⟨Subgroup.subset_closure (h x hx).1, Subgroup.subset_closure (h x hx).2⟩
    | one => simp [one_mem]
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact ⟨mul_mem hx.1 hy.1, mul_mem hx.2 hy.2⟩
    | inv x _ hx =>
      rw [map_inv]
      exact ⟨inv_mem hx.1, inv_mem hx.2⟩
  · rintro ⟨a, b⟩
    have k1 : ∀ s ∈ Subgroup.closure S₁, u.symm (s, 1) ∈ Subgroup.closure S := fun s hs => by
      induction hs using Subgroup.closure_induction with
      | mem x hx => exact Subgroup.subset_closure (h1 x hx)
      | one => exact (show u.symm (1, 1) = 1 from map_one u.symm) ▸ one_mem _
      | mul x y _ _ hx hy =>
        have : ((x * y, 1) : G₁ × G₂) = (x, 1) * (y, 1) := by simp
        rw [this, map_mul]; exact mul_mem hx hy
      | inv x _ hx =>
        have : ((x⁻¹, 1) : G₁ × G₂) = (x, 1)⁻¹ := by simp
        rw [this, map_inv]; exact inv_mem hx
    have k2 : ∀ s ∈ Subgroup.closure S₂, u.symm (1, s) ∈ Subgroup.closure S := fun s hs => by
      induction hs using Subgroup.closure_induction with
      | mem x hx => exact Subgroup.subset_closure (h2 x hx)
      | one => exact (show u.symm (1, 1) = 1 from map_one u.symm) ▸ one_mem _
      | mul x y _ _ hx hy =>
        have : ((1, x * y) : G₁ × G₂) = (1, x) * (1, y) := by simp
        rw [this, map_mul]; exact mul_mem hx hy
      | inv x _ hx =>
        have : ((1, x⁻¹) : G₁ × G₂) = (1, x)⁻¹ := by simp
        rw [this, map_inv]; exact inv_mem hx
    have e : g = u.symm ((u g).1, 1) * u.symm (1, (u g).2) := by
      rw [← map_mul]
      simp
    rw [e]
    exact mul_mem (k1 _ a) (k2 _ b)

def restr (u : G ≃* G₁ × G₂) (H : Subgroup G) (H₁ : Subgroup G₁) (H₂ : Subgroup G₂)
    (hu : ∀ g, g ∈ H ↔ (u g).1 ∈ H₁ ∧ (u g).2 ∈ H₂) : H ≃* H₁ × H₂ where
  toFun t := (⟨(u t).1, ((hu _).1 t.2).1⟩, ⟨(u t).2, ((hu _).1 t.2).2⟩)
  invFun s := ⟨u.symm (s.1, s.2), (hu _).2 (by simp)⟩
  left_inv t := Subtype.ext (by simp)
  right_inv s := by simp
  map_mul' s t := by
    apply Prod.ext <;> apply Subtype.ext <;> simp
end grp

variable {F : Type} [NormedField F] [Gd F]
variable {C C₁ C₂ : Type} [CommRing C] [Algebra F C] [CommRing C₁] [Algebra F C₁] [CommRing C₂] [Algebra F C₂]

def uE (P : C ≃ₐ[F] C₁ × C₂) : Cˣ ≃* C₁ˣ × C₂ˣ := (Units.mapEquiv P.toMulEquiv).trans MulEquiv.prodUnits

theorem coe_fst_uE (P : C ≃ₐ[F] C₁ × C₂) (t : Cˣ) : (((uE P t).1 : C₁ˣ) : C₁) = (P t).1 := rfl
theorem coe_snd_uE (P : C ≃ₐ[F] C₁ × C₂) (t : Cˣ) : (((uE P t).2 : C₂ˣ) : C₂) = (P t).2 := rfl
theorem coe_inv_fst_uE (P : C ≃ₐ[F] C₁ × C₂) (t : Cˣ) : ((((uE P t).1)⁻¹ : C₁ˣ) : C₁) = (P ((t⁻¹ : Cˣ) : C)).1 := rfl
theorem coe_inv_snd_uE (P : C ≃ₐ[F] C₁ × C₂) (t : Cˣ) : ((((uE P t).2)⁻¹ : C₂ˣ) : C₂) = (P ((t⁻¹ : Cˣ) : C)).2 := rfl

theorem coe_uE_symm (P : C ≃ₐ[F] C₁ × C₂) (s : C₁ˣ × C₂ˣ) : (((uE P).symm s : Cˣ) : C) = P.symm ((s.1 : C₁), (s.2 : C₂)) := by
  apply P.injective
  rw [AlgEquiv.apply_symm_apply]
  have := (uE P).apply_symm_apply s
  exact Prod.ext (congrArg (fun z : C₁ˣ × C₂ˣ => ((z.1 : C₁ˣ) : C₁)) this) (congrArg (fun z : C₁ˣ × C₂ˣ => ((z.2 : C₂ˣ) : C₂)) this)

theorem int_map {D : Type} [CommRing D] [Algebra F D] (f : C →ₐ[F] D) {x : C} (hx : IsIntegral (oF F) x) :
    IsIntegral (oF F) (f x) :=
  hx.map (f.restrictScalars (oF F))

theorem int_pair {x : C₁} {y : C₂} (hx : IsIntegral (oF F) x) (hy : IsIntegral (oF F) y) : IsIntegral (oF F) (x, y) := by
  obtain ⟨f, hf, h1⟩ := hx
  obtain ⟨g, hg, h2⟩ := hy
  refine ⟨f * g, hf.mul hg, ?_⟩
  have h1' : Polynomial.aeval x f = 0 := h1
  have h2' : Polynomial.aeval y g = 0 := h2
  show Polynomial.aeval (x, y) (f * g) = 0
  have e1 := Polynomial.aeval_algHom_apply ((AlgHom.fst F C₁ C₂).restrictScalars (oF F)) (x, y) (f * g)
  have e2 := Polynomial.aeval_algHom_apply ((AlgHom.snd F C₁ C₂).restrictScalars (oF F)) (x, y) (f * g)
  refine Prod.ext ?_ ?_
  · have e3 : (Polynomial.aeval (x, y) (f * g)).1 = Polynomial.aeval x (f * g) := e1.symm
    rw [e3, map_mul, h1', zero_mul]; rfl
  · have e3 : (Polynomial.aeval (x, y) (f * g)).2 = Polynomial.aeval y (f * g) := e2.symm
    rw [e3, map_mul, h2', mul_zero]; rfl

theorem mem_integralUnits_prod_iff (P : C ≃ₐ[F] C₁ × C₂) (t : Cˣ) :
    t ∈ OAu (F := F) C ↔ (uE P t).1 ∈ OAu (F := F) C₁ ∧ (uE P t).2 ∈ OAu (F := F) C₂ := by
  refine mem_closure_iff_fst_and_snd_mem_closure (uE P) ?_ ?_ ?_ t
  · rintro t ⟨h1, h2⟩
    exact ⟨⟨int_map ((AlgHom.fst F C₁ C₂).comp P.toAlgHom) h1, int_map ((AlgHom.fst F C₁ C₂).comp P.toAlgHom) h2⟩,
      ⟨int_map ((AlgHom.snd F C₁ C₂).comp P.toAlgHom) h1, int_map ((AlgHom.snd F C₁ C₂).comp P.toAlgHom) h2⟩⟩
  · rintro s ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [coe_uE_symm]
      exact int_map P.symm.toAlgHom (int_pair h1 isIntegral_one)
    · have : ((uE P).symm (s, 1))⁻¹ = (uE P).symm (s⁻¹, 1) := by rw [← map_inv]; simp
      rw [this, coe_uE_symm]
      exact int_map P.symm.toAlgHom (int_pair h2 isIntegral_one)
  · rintro s ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [coe_uE_symm]
      exact int_map P.symm.toAlgHom (int_pair isIntegral_one h1)
    · have : ((uE P).symm (1, s))⁻¹ = (uE P).symm (1, s⁻¹) := by rw [← map_inv]; simp
      rw [this, coe_uE_symm]
      exact int_map P.symm.toAlgHom (int_pair isIntegral_one h2)

section nm
variable [FiniteDimensional F C₁] [FiniteDimensional F C₂]

theorem norm_pair (x : C₁) (y : C₂) : Algebra.norm F (x, y) = Algebra.norm F x * Algebra.norm F y := by
  rw [Algebra.norm_apply, Algebra.norm_apply, Algebra.norm_apply, ← LinearMap.det_prodMap]
  congr 1

theorem norm_P (P : C ≃ₐ[F] C₁ × C₂) (c : C) : Algebra.norm F c = Algebra.norm F (P c).1 * Algebra.norm F (P c).2 := by
  rw [← norm_pair, Prod.mk.eta, Algebra.norm_eq_of_algEquiv]
end nm

variable {q : ℕ} {ϖ : F}

theorem vN_eq_vN_fst_add_vN_snd [FiniteDimensional F C] [FiniteDimensional F C₁] [FiniteDimensional F C₂] (h : LF F q ϖ) (P : C ≃ₐ[F] C₁ × C₂) (t : Cˣ) :
    algebraNormValuation ϖ t = algebraNormValuation ϖ (uE P t).1 + algebraNormValuation ϖ (uE P t).2 := by
  apply normValuation_eq_of_norm_eq h
  rw [norm_P P, norm_mul, zpow_add₀ (norm_pos_iff.2 h.ne).ne', ← norm_algebraNorm_eq_zpow_normValuation h, ← norm_algebraNorm_eq_zpow_normValuation h]
  rfl

def prodProdSplitEquiv (P : C ≃ₐ[F] C₁ × C₂) : (C × C) ≃ₗ[F] (C₁ × C₁) × (C₂ × C₂) :=
  (P.toLinearEquiv.prodCongr P.toLinearEquiv).trans (LinearEquiv.prodProdProdComm F C₁ C₂ C₁ C₂)

theorem gG_apply_eq_pair (P : C ≃ₐ[F] C₁ × C₂) (x : C × C) :
    prodProdSplitEquiv P x = (((P x.1).1, (P x.2).1), ((P x.1).2, (P x.2).2)) := rfl

def tG (P : C ≃ₐ[F] C₁ × C₂) (Φ₁ : C₁ × C₁ → ℂ) (Φ₂ : C₂ × C₂ → ℂ) (x : C × C) : ℂ := Φ₁ (prodProdSplitEquiv P x).1 * Φ₂ (prodProdSplitEquiv P x).2

theorem linearOrbitalIntegral_prod_mul [FiniteDimensional F C] [FiniteDimensional F C₁] [FiniteDimensional F C₂] (h : LF F q ϖ) (P : C ≃ₐ[F] C₁ × C₂)
    {Φ₁ : C₁ × C₁ → ℂ} {Φ₂ : C₂ × C₂ → ℂ} (s1 : IsSchwartzBruhat₄ (F := F) Φ₁) (s2 : IsSchwartzBruhat₄ (F := F) Φ₂)
    (i1 : IsIntegralUnitInvariant (F := F) Φ₁) (i2 : IsIntegralUnitInvariant (F := F) Φ₂) (c : Cˣ) :
    GeneralLinearOrbitalIntegral ϖ (tG P Φ₁ Φ₂) c = GeneralLinearOrbitalIntegral ϖ Φ₁ ((uE P c).1 : C₁ˣ) * GeneralLinearOrbitalIntegral ϖ Φ₂ ((uE P c).2 : C₂ˣ) := by
  simp only [linearOrbitalIntegral_eq_cosetSum]
  refine QS_prod_of_eq_mul (uE P) (mem_integralUnits_prod_iff P) (RI_of_invGL h i1 _) (RI_of_invGL h i2 _) (fun g => ?_) (fin_gl ϖ s1 _) (fin_gl ϖ s2 _)
  unfold sG tG
  rw [vN_eq_vN_fst_add_vN_snd h P g, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  have e1 : (prodProdSplitEquiv P ((g : C), (c : C) * ((g⁻¹ : Cˣ) : C))).1 =
      ((((uE P g).1 : C₁ˣ) : C₁), (((uE P c).1 : C₁ˣ) : C₁) * ((((uE P g).1)⁻¹ : C₁ˣ) : C₁)) := by
    rw [gG_apply_eq_pair, coe_fst_uE, coe_fst_uE, coe_inv_fst_uE]; simp
  have e2 : (prodProdSplitEquiv P ((g : C), (c : C) * ((g⁻¹ : Cˣ) : C))).2 =
      ((((uE P g).2 : C₂ˣ) : C₂), (((uE P c).2 : C₂ˣ) : C₂) * ((((uE P g).2)⁻¹ : C₂ˣ) : C₂)) := by
    rw [gG_apply_eq_pair, coe_snd_uE, coe_snd_uE, coe_inv_snd_uE]; simp
  rw [e1, e2]; ring
end UnitaryTraceFormula.SchwartzProductAlgebras
end
end
