import Gln.ArtinConjecture.AllFields.GaloisPoints.Properties
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Rank
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.ThreeTermComplex

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.YArrows1
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module ArtinAllFields ArtinAllFields.Gal Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

def sol {A M c X X' : Type} [CommRing M] [Fintype c] (f : A → M) (U : X → c → A) (V : X' → c → A) :
    (c → M) →ₗ[M] (X → M) × (X' → M) where
  toFun x := (fun g => (f ∘ U g) ⬝ᵥ x, fun v => (f ∘ V v) ⬝ᵥ x)
  map_add' x y := by ext <;> simp [dotProduct_add]
  map_smul' r x := by ext <;> simp [dotProduct_smul]

variable {S : F.Lev} {A : Type} [CommRing A] {I : Ideal A} {ℓ : F.G → A} {sl : F.Prime → A} {side : Bool}
  {u : F.Prime → F.G → A}

variable (S I ℓ sl side u) in
def IsModel {c k : Type} [Fintype c] (Q : Matrix k c A) (U : F.G → c → A) (V : F.Prime → c → A) : Prop :=
  ∀ (M : Type) [CommRing M] [Algebra A M], (∀ a ∈ I, algebraMap A M a = 0) →
    Set.BijOn (sol (algebraMap A M) U V) {x | Q.map (algebraMap A M) *ᵥ x = 0}
      (arrows S A (algebraMap A M ∘ ℓ) (algebraMap A M ∘ sl) side fun v => algebraMap A M ∘ u v :
        Submodule M ((F.G → M) × (F.Prime → M)))

theorem exists_model [IsCNL A] [ResFin p A] (h1 : ℓ 1 - 1 ∈ I)
    (hm : ∀ g h, ℓ (g * h) - ℓ g * ℓ h ∈ I) (hc : IsCont A ℓ) (hu : ∀ g ∈ inertiaOff F.G S.set, ℓ g - 1 ∈ I) :
    ∃ (c k : Type) (_ : Fintype c) (_ : Fintype k) (Q : Matrix k c A) (U : F.G → c → A) (V : F.Prime → c → A),
      IsModel S I ℓ sl side u Q U V := by
  classical
  let π := Ideal.Quotient.mk I
  let ρ : MatRep F.G Unit (A ⧸ I) :=
    { toFun := fun g => Matrix.of fun _ _ => π (ℓ g)
      map_one' := by
        ext i j
        rw [Matrix.of_apply, Subsingleton.elim i j, Matrix.one_apply_eq]
        exact (Ideal.Quotient.eq.2 h1).trans (map_one _)
      map_mul' := fun g h => by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_unique, π]
        rw [← _root_.map_mul]
        exact Ideal.Quotient.eq.2 (hm g h) }
  have hρ : ρ.IsRep A S.set :=
    { p_mem := ResFin.p_mem p A
      cont := fun _ _ => hc.map (Algebra.linearMap A (A ⧸ I))
      unr := fun g hg => by
        ext i j
        rw [Subsingleton.elim i j, Matrix.one_apply_eq]
        exact (Ideal.Quotient.eq.2 (hu g hg)).trans (map_one _) }
  obtain ⟨m, n, D, w, -, P, -, -⟩ := hρ.exists_presents_Z1 (E.complex.mono F.le) S.isLevel
  choose D' hD using fun i j => Ideal.Quotient.mk_surjective (D i j)
  choose w' hw using fun g j => Ideal.Quotient.mk_surjective (w g () j)
  let W := {v : F.Prime // Wild v ∧ up v = side}
  have : Finite W :=
    ((wildLev F).primes.finite_toSet.subset fun v hv => (wildLev F).mem_primes.2 hv.1).to_subtype
  have := Fintype.ofFinite W
  let U : F.G → (Fin n ⊕ W) → A := fun g => Sum.elim (w' g) 0
  let V : F.Prime → (Fin n ⊕ W) → A := fun v => Sum.elim 0 fun v' => if v'.1 = v then 1 else 0
  let Rw : Set ((Fin n ⊕ W) → A) := Set.range (fun i => Sum.elim (D' i) 0) ∪
    (fun v => U (tau v) - sl v • U (frob v)) '' {v | Deep v} ∪ {r | ∃ v : W, ∃ g ∈ Dec v.1, r = U g - u v g • V v}
  obtain ⟨T, hT⟩ : (Submodule.span A Rw).FG := IsNoetherian.noetherian _
  refine ⟨Fin n ⊕ W, T, inferInstance, inferInstance, Matrix.of fun r => r.1, U, V, fun M _ _ hI => ?_⟩
  let φ : A ⧸ I →+* M := Ideal.Quotient.lift I (algebraMap A M) hI
  letI : Algebra (A ⧸ I) M := φ.toAlgebra
  haveI : IsScalarTower A (A ⧸ I) M := .of_algebraMap_eq fun _ => rfl
  have hsm (a : A) (y : M) : π a • y = algebraMap A M a * y := rfl
  have hten (g : F.G) (y : Unit → M) : ρ.tensor M g y () = algebraMap A M (ℓ g) * y () :=
    by
    show ∑ j, π (ℓ g) • y j = _
    rw [Fintype.sum_unique]
    exact hsm _ _
  let ev (x : (Fin n ⊕ W) → M) : ((Fin n ⊕ W) → A) →ₗ[A] M := Fintype.linearCombination A x
  have hev (x) (r : (Fin n ⊕ W) → A) : ev x r = (algebraMap A M ∘ r) ⬝ᵥ x := by
    simp [ev, Fintype.linearCombination_apply, dotProduct, Algebra.smul_def]
  have evU (x) (g : F.G) : ev x (U g) = mvec (w g) (x ∘ Sum.inl) () := by
    simp [hev, dotProduct, mvec, U, ← hsm, π, hw, Fintype.sum_sum_type]
  have evD (x) (i : Fin m) : ev x (Sum.elim (D' i) 0) = mvec D (x ∘ Sum.inl) i := by
    simp [hev, dotProduct, mvec, ← hsm, π, hD, Fintype.sum_sum_type]
  have evV (x) (v : W) : ev x (V v) = x (Sum.inr v) := by
    simp [hev, dotProduct, V, Fintype.sum_sum_type, apply_ite (algebraMap A M), ite_mul, Subtype.val_inj]
    exact (Fintype.sum_eq_single v fun y hy => if_neg hy).trans (if_pos rfl)
  have evV0 (x) (v : F.Prime) (hv : ¬ (Wild v ∧ up v = side)) : ev x (V v) = 0 := by
    have : ∀ v' : W, v'.1 ≠ v := fun v' e => hv (e ▸ v'.2)
    simp [hev, dotProduct, V, Fintype.sum_sum_type, this]
  have rows (x : (Fin n ⊕ W) → M) :
      (Matrix.of fun r : T => r.1).map (algebraMap A M) *ᵥ x = 0 ↔ ∀ r ∈ Rw, ev x r = 0 := by
    constructor
    · intro h r hr
      have le : Submodule.span A (T : Set ((Fin n ⊕ W) → A)) ≤ LinearMap.ker (ev x) :=
        Submodule.span_le.2 fun t ht => (hev x t).trans (congrFun h ⟨t, ht⟩)
      exact le (hT.ge (Submodule.subset_span hr))
    · intro h
      funext t
      have le : Submodule.span A Rw ≤ LinearMap.ker (ev x) := Submodule.span_le.2 h
      exact (hev x t.1).symm.trans (le (hT.le (Submodule.subset_span t.2)))
  have hsol (x) : sol (algebraMap A M) U V x = (fun g => ev x (U g), fun v => ev x (V v)) := by
    simp [sol, hev]
  refine ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun h hh => ?_⟩
  · have hx' := (rows x).1 hx
    have hD0 : mvec D (x ∘ Sum.inl) = 0 := funext fun i => (evD x i).symm.trans (hx' _ (.inl (.inl ⟨i, rfl⟩)))
    have C := (P M).mapsTo hD0
    rw [hsol]
    refine ⟨fun g g' => ?_, (C.cont.apply ()).congr fun g => (evU x g).symm, fun g hg => ?_, fun v hv => ?_,
      fun v hv g hg => ?_, fun v hv => evV0 x v hv⟩
    · have := congrFun (C.mul g g') ()
      simp only [Pi.add_apply, hten, ← evU] at this
      exact this
    · exact (evU x g).trans (congrFun (C.unr g hg) ())
    · have := hx' _ (.inl (.inr ⟨v, hv, rfl⟩))
      rwa [map_sub, map_smul, Algebra.smul_def, sub_eq_zero] at this
    · have := hx' _ (.inr ⟨⟨v, hv⟩, g, hg, rfl⟩)
      rwa [map_sub, map_smul, Algebra.smul_def, sub_eq_zero] at this
  · rw [hsol, hsol, Prod.mk.injEq] at e
    have hD0 {x} (hx : x ∈ {x : (Fin n ⊕ W) → M | (Matrix.of fun r : T => r.1).map (algebraMap A M) *ᵥ x = 0}) :
        mvec D (x ∘ Sum.inl) = 0 := funext fun i => (evD x i).symm.trans ((rows x).1 hx _ (.inl (.inl ⟨i, rfl⟩)))
    have el := (P M).injOn (hD0 hx) (hD0 hy) (funext fun g => funext fun _ => by
      simpa only [← evU] using congrFun e.1 g)
    funext j
    cases j with
    | inl j => exact congrFun el j
    | inr v => simpa only [evV] using congrFun e.2 v.1
  · obtain ⟨hmul, hcont, hunr, hdeep, hwild, hzero⟩ := hh
    have hb : (fun g (_ : Unit) => h.1 g) ∈ ρ.Z1 A S.set M :=
      ⟨fun g g' => funext fun _ => (hmul g g').trans (congrArg (h.1 g + ·) (hten g fun _ => h.1 g').symm),
        .pi fun _ => hcont, fun g hg => funext fun _ => hunr g hg⟩
    obtain ⟨a, ha, ea⟩ := (P M).surjOn hb
    let x : (Fin n ⊕ W) → M := Sum.elim a fun v => h.2 v.1
    have eU (g) : ev x (U g) = h.1 g := (evU x g).trans (congrFun (congrFun ea g) ())
    refine ⟨x, (rows x).2 ?_, ?_⟩
    · rintro r ((⟨i, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, g, hg, rfl⟩)
      · exact (evD x i).trans (congrFun ha i)
      · rw [map_sub, map_smul, Algebra.smul_def, eU, eU, sub_eq_zero]
        exact hdeep v hv
      · rw [map_sub, map_smul, Algebra.smul_def, eU, evV, sub_eq_zero]
        exact hwild v v.2 g hg
    · rw [hsol]
      refine Prod.ext (funext eU) (funext fun v => ?_)
      by_cases hv : Wild v ∧ up v = side
      · exact evV x ⟨v, hv⟩
      · exact (evV0 x v hv).trans (hzero v hv).symm

section
variable {c k : Type} [Fintype c] {Q : Matrix k c A} {U : F.G → c → A} {V : F.Prime → c → A}
  {K : Type} [Field K] [Algebra A K]

theorem IsModel.finite (H : IsModel S I ℓ sl side u Q U V) (hI : ∀ a ∈ I, algebraMap A K a = 0) :
    FiniteDimensional K (arrows S A (algebraMap A K ∘ ℓ) (algebraMap A K ∘ sl) side fun v => algebraMap A K ∘ u v :
      Submodule K ((F.G → K) × (F.Prime → K))) :=
  Module.Finite.of_surjective
    ((sol (algebraMap A K) U V).restrict (p := LinearMap.ker (Q.map (algebraMap A K)).mulVecLin)
      fun _ hx => (H K hI).mapsTo hx)
    fun y => let ⟨x, hx, e⟩ := (H K hI).surjOn y.2; ⟨⟨x, hx⟩, Subtype.ext e⟩

theorem IsModel.finrank_add_rank [Fintype k] (H : IsModel S I ℓ sl side u Q U V) (hI : ∀ a ∈ I, algebraMap A K a = 0) :
    finrank K (arrows S A (algebraMap A K ∘ ℓ) (algebraMap A K ∘ sl) side fun v => algebraMap A K ∘ u v :
      Submodule K ((F.G → K) × (F.Prime → K))) + (Q.map (algebraMap A K)).rank = Fintype.card c := by
  let φ := (sol (algebraMap A K) U V).restrict (p := LinearMap.ker (Q.map (algebraMap A K)).mulVecLin)
    fun _ hx => (H K hI).mapsTo hx
  have hφ : Function.Bijective φ := (H K hI).bijective
  rw [← (LinearEquiv.ofBijective φ hφ).finrank_eq, add_comm, Matrix.rank, LinearMap.finrank_range_add_finrank_ker,
    finrank_pi]

end

theorem IsModel.openOn {c k : Type} [Fintype c] [Fintype k] {Q : Matrix k c A} {U : F.G → c → A} {V : F.Prime → c → A}
    (H : IsModel S I ℓ sl side u Q U V) (r : ℕ) : OpenOn I fun z : Point A =>
      finrank z.k (arrows S A (z.f ∘ ℓ) (z.f ∘ sl) side fun v => z.f ∘ u v : Submodule z.k _) ≤ r := by
  let s := Fintype.card c - r
  refine ⟨Ideal.span (Set.range fun ab : (Fin s → k) × (Fin s → c) => (Q.submatrix ab.1 ab.2).det), fun z hz => ?_⟩
  have e : finrank z.k (arrows S A (z.f ∘ ℓ) (z.f ∘ sl) side fun v => z.f ∘ u v : Submodule z.k _) +
    (Q.map z.f).rank = Fintype.card c := H.finrank_add_rank (K := z.k) fun a ha => hz ha
  have : finrank z.k (arrows S A (z.f ∘ ℓ) (z.f ∘ sl) side fun v => z.f ∘ u v : Submodule z.k _) ≤ r ↔
      s ≤ (Q.map z.f).rank := by
    omega
  refine this.trans ?_
  rw [ArtinSoluble.Charts.le_rank_iff, Ideal.span_le, Set.range_subset_iff, not_forall]
  simp only [SetLike.mem_coe, Point.mem_ker, RingHom.map_det, RingHom.mapMatrix_apply, submatrix_map, Prod.exists]

theorem cont_gens {R T : Type} [CommRing R] [Algebra A R] [TopologicalSpace T] {h : T → R} (a : IsCont A h) :
    ∃ G : Finset R, ∀ (m : ℕ) (P : AddSubgroup R),
      (∀ b ∈ Ring.jacobson A ^ m, ∀ g ∈ G, algebraMap A R b * g ∈ P) →
        (m = 0 → ∀ t, h t ∈ P) ∧ ∀ t, ∀ᶠ t' in nhds t, h t' - h t ∈ P := by
  obtain ⟨N, ⟨G, rfl⟩, mem, c⟩ := a
  refine ⟨G, fun m P hP => ?_⟩
  have key : ∀ x ∈ Submodule.span A (G : Set R), ∀ b ∈ Ring.jacobson A ^ m, algebraMap A R b * x ∈ P := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem g hg => exact fun b hb => hP b hb g hg
    | zero => exact fun b _ => by simp [P.zero_mem]
    | add x y _ _ hx hy => exact fun b hb => by rw [mul_add]; exact P.add_mem (hx b hb) (hy b hb)
    | smul r x _ hx =>
      intro b hb
      rw [Algebra.smul_def, ← mul_assoc, ← _root_.map_mul]
      exact hx _ (Ideal.mul_mem_right _ _ hb)
  refine ⟨fun e t => ?_, fun t => (c m t).mono fun s hs => ?_⟩
  · subst e
    simpa using key _ (mem t) 1 (by simp)
  · exact Submodule.smul_induction_on hs (fun b hb x hx => by rw [Algebra.smul_def]; exact key x hx b hb)
      fun _ _ => P.add_mem

theorem cont_change [IsCNL A] [ResFin p A] {R T : Type} [CommRing R] [Algebra A R] [TopologicalSpace T]
    (hp : IsNilpotent (p : R)) (f : A →+* R) {e : A → R} {s : Set A} (he : e ∈ Der (algebraMap A R) s)
    (hf : ∀ a, f a = algebraMap A R a + e a) {h : T → R}
    (a : @IsCont A _ T R _ _ f.toAlgebra.toModule h) : IsCont A h := by
  obtain ⟨G, hG⟩ : ∃ G : Finset R, ∀ (m : ℕ) (P : AddSubgroup R),
      (∀ b ∈ Ring.jacobson A ^ m, ∀ g ∈ G, f b * g ∈ P) →
        (m = 0 → ∀ t, h t ∈ P) ∧ ∀ t, ∀ᶠ t' in nhds t, h t' - h t ∈ P :=
    @cont_gens A _ R T _ f.toAlgebra _ h a
  have := Univ.isFFinite p A
  obtain ⟨N₁, fg₁, mem₁, H⟩ := Univ.der_fg hp (Univ.toDer he)
  let N₀ := Submodule.span A (G : Set R)
  have fg₀ : N₀.FG := Submodule.fg_span G.finite_toSet
  refine ⟨N₀ ⊔ N₁ * N₀, fg₀.sup (fg₁.mul fg₀), ?_, fun m t => ?_⟩
  · refine (hG 0 (N₀ ⊔ N₁ * N₀).toAddSubgroup fun b _ g hg => ?_).1 rfl
    rw [hf, add_mul, ← Algebra.smul_def]
    exact Submodule.add_mem_sup (N₀.smul_mem b (Submodule.subset_span hg))
      (Submodule.mul_mem_mul (mem₁ b) (Submodule.subset_span hg))
  · refine (hG (m + 1) (Ring.jacobson A ^ m • (N₀ ⊔ N₁ * N₀)).toAddSubgroup fun b hb g hg => ?_).2 t
    rw [hf, add_mul, ← Algebra.smul_def]
    refine add_mem (Submodule.smul_mem_smul (Ideal.pow_le_pow_right m.le_succ hb)
      (Submodule.mem_sup_left (Submodule.subset_span hg))) ?_
    suffices key : ∀ x ∈ Ring.jacobson A ^ m • N₁, x * g ∈ Ring.jacobson A ^ m • (N₀ ⊔ N₁ * N₀) from
      key _ (H _ m b hb)
    intro x hx'
    refine Submodule.smul_induction_on hx' (fun r hr x hx => ?_) fun x y hx hy => ?_
    · rw [smul_mul_assoc]
      exact Submodule.smul_mem_smul hr (Submodule.mem_sup_right (Submodule.mul_mem_mul hx (Submodule.subset_span hg)))
    · rw [add_mul]; exact add_mem hx hy

open TrivSqZeroExt in
theorem IsModel.deform [IsCNL A] [ResFin p A] {c k : Type} [Fintype c] [Fintype k] {Q : Matrix k c A}
    {U : F.G → c → A} {V : F.Prime → c → A} (H : IsModel S I ℓ sl side u Q U V) (hp : (p : A) ∈ I) {y z : Point A}
    (hy : I ≤ y.ker) (le : y.ker ≤ z.ker)
    (e : finrank y.k (arrows S A (y.f ∘ ℓ) (y.f ∘ sl) side fun v => y.f ∘ u v : Submodule y.k _) =
      finrank z.k (arrows S A (z.f ∘ ℓ) (z.f ∘ sl) side fun v => z.f ∘ u v : Submodule z.k _))
    {d : A → z.k} (hd : d ∈ Der z.f y.ker) {h : (F.G → z.k) × (F.Prime → z.k)}
    (hh : h ∈ arrows S A (z.f ∘ ℓ) (z.f ∘ sl) side fun v => z.f ∘ u v)
    (f' : A → DualNumber z.k) (hf : ∀ a, f' a = inl (z.f a) + inr (d a)) :
    ∃ h' ∈ arrows S A (f' ∘ ℓ) (f' ∘ sl) side (fun v => f' ∘ u v), fst ∘ h'.1 = h.1 ∧ fst ∘ h'.2 = h.2 := by
  classical
  obtain ⟨dadd, dmul, dker⟩ := hd
  have d0 : d 0 = 0 := dker 0 y.ker.zero_mem
  have d1 : d 1 = 0 := by simpa using dmul 1 1
  let g : A →+* DualNumber z.k :=
    { toFun := f'
      map_one' := by simp [hf, d1]
      map_zero' := by simp [hf, d0]
      map_add' := fun a b => by simp only [hf, map_add, dadd, inl_add, inr_add]; abel
      map_mul' := fun a b => by
        apply TrivSqZeroExt.ext <;> simp [hf, dmul, mul_comm] }
  have hz : I ≤ z.ker := hy.trans le
  have gker (a : A) (ha : a ∈ y.ker) : g a = 0 := by
    show f' a = 0
    simp [hf, dker a ha, show z.f a = 0 from le ha]
  have ez : finrank z.k (arrows S A (z.f ∘ ℓ) (z.f ∘ sl) side fun v => z.f ∘ u v : Submodule z.k _) +
    (Q.map z.f).rank = Fintype.card c := H.finrank_add_rank (K := z.k) fun a ha => hz ha
  have ey : finrank y.k (arrows S A (y.f ∘ ℓ) (y.f ∘ sl) side fun v => y.f ∘ u v : Submodule y.k _) +
    (Q.map y.f).rank = Fintype.card c := H.finrank_add_rank (K := y.k) fun a ha => hy ha
  obtain ⟨r, hr⟩ : ∃ r, (Q.map z.f).rank = r := ⟨_, rfl⟩
  obtain ⟨i, j, hij⟩ := (ArtinSoluble.Charts.le_rank_iff _ _).1 hr.ge
  rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hij
  let G := Q.submatrix i id
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, (Q.submatrix i j).det = Δ := ⟨_, rfl⟩
  rw [hΔ] at hij
  obtain ⟨X₀, hX₀⟩ := ArtinSoluble.L.Blk.BlockBundleRank.exists_cof G j
  rw [show G.submatrix id j = Q.submatrix i j from rfl, hΔ] at hX₀
  let X : Matrix c c A := Δ • 1 - X₀ * G
  have GX : G * X = 0 := by
    simp [X, Matrix.mul_sub, ← Matrix.mul_assoc, hX₀]
  have kery (x : c → y.k) (hx : G.map y.f *ᵥ x = 0) : Q.map y.f *ᵥ x = 0 := by
    have rG : r ≤ (G.map y.f).rank := by
      refine (ArtinSoluble.Charts.le_rank_iff _ _).2 ⟨id, j, ?_⟩
      rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      show y.f (Q.submatrix i j).det ≠ 0
      rw [hΔ]
      exact fun h0 => hij (le h0)
    have sub : LinearMap.ker (Q.map y.f).mulVecLin ≤ LinearMap.ker (G.map y.f).mulVecLin := fun x hx => by
      rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
      exact funext fun a => congrFun hx (i a)
    have a1 := (G.map y.f).mulVecLin.finrank_range_add_finrank_ker
    have a2 := (Q.map y.f).mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_pi] at a1 a2
    simp only [Matrix.rank] at rG hr ez ey
    have := Submodule.eq_of_le_of_finrank_le sub (by omega)
    simpa using this.ge (show x ∈ LinearMap.ker (G.map y.f).mulVecLin by simpa using hx)
  have QX (a b) : (Q * X) a b ∈ y.ker := by
    have hcol := kery (fun q => y.f (X q b)) (funext fun q => by
      have := congrArg y.f (congrFun (congrFun GX q) b)
      simpa [Matrix.mul_apply, mulVec, dotProduct] using this)
    have := congrFun hcol a
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  obtain ⟨x₀, hx₀, rfl⟩ : h ∈ sol z.f U V '' {x | Q.map z.f *ᵥ x = 0} :=
    (H z.k fun a ha => hz ha).surjOn hh
  let x : c → DualNumber z.k := X.map g *ᵥ fun q => inl ((z.f Δ)⁻¹ * x₀ q)
  have fstg : (TrivSqZeroExt.fstHom z.k z.k z.k).toRingHom.comp g = z.f := RingHom.ext fun a => by
    show fst (f' a) = z.f a
    simp [hf]
  have fstg' (a : A) : fst (g a) = z.f a := RingHom.congr_fun fstg a
  have hfst : fst ∘ x = x₀ := by
    have G0 : G.map z.f *ᵥ x₀ = 0 := funext fun a => congrFun hx₀ (i a)
    have : X.map z.f *ᵥ x₀ = z.f Δ • x₀ := by
      have : X.map z.f = z.f Δ • 1 - X₀.map z.f * G.map z.f := by
        rw [← Matrix.map_mul]
        ext a b
        simp [X, Matrix.one_apply, apply_ite z.f, Matrix.mul_apply]
      rw [this, sub_mulVec, ← mulVec_mulVec, G0, mulVec_zero, sub_zero, smul_mulVec, one_mulVec]
    funext q
    have := congrFun this q
    simp only [Function.comp, x, mulVec, dotProduct, Matrix.map_apply, fst_sum, fst_mul, fst_inl, fstg',
      Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [Finset.sum_congr rfl fun b _ => show z.f (X q b) * ((z.f Δ)⁻¹ * x₀ b) = (z.f Δ)⁻¹ * (z.f (X q b) * x₀ b) by ring,
      ← Finset.mul_sum, this, inv_mul_cancel_left₀ hij]
  have hx : Q.map g *ᵥ x = 0 := by
    show Q.map g *ᵥ (X.map g *ᵥ _) = 0
    rw [mulVec_mulVec, ← Matrix.map_mul, show (Q * X).map g = 0 from Matrix.ext fun a b => gker _ (QX a b), zero_mulVec]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    (@H (DualNumber z.k) _ g.toAlgebra fun a ha => gker a (hy ha)).mapsTo hx
  refine ⟨sol g U V x, ⟨h1, ?_, h3, h4, h5, h6⟩, funext fun t => ?_, funext fun t => ?_⟩
  · have pz : (p : z.k) = 0 := by simpa using show z.f (p : A) = 0 from hz hp
    refine cont_change (p := p) ⟨1, ?_⟩ g (e := fun a => inr (d a)) (s := ∅) ⟨fun a b => ?_, fun a b => ?_, by simp⟩
      (fun a => hf a) h2
    · rw [pow_one]; ext <;> simp [pz]
    · apply TrivSqZeroExt.ext <;> simp [dadd]
    · apply TrivSqZeroExt.ext <;> simp [dmul, TrivSqZeroExt.algebraMap_eq_inl'] <;>
        exact (show z.f a * d b + z.f b * d a = d b * z.f a + d a * z.f b by ring)
  all_goals
    show fst (_ ⬝ᵥ x) = _ ⬝ᵥ x₀
    simp [dotProduct, fst_sum, ← hfst, fstg']

end ArtinAllFieldsProofs.YArrows1
