import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.InitialGaloisForm.BoundaryPairDensity
open Filter Topology
open scoped commutatorElement Matrix
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace ArtinSoluble.L.Multivectors.SeedGaloisForm
open Chars Function
open Blk (H IsSec Off Frame twist Shift Spec ofGal wtPoly)
open Crys (coc)
open Crys.Kur (NoColl InHalf)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G V : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]
  [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C]
  [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  [Fintype V] [DecidableEq V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)]
  {β δ : Blocks N A K} {E : Edge p G} {Fr : ∀ v, Frame (K v)} {Bd : ∀ v, Blk.Bd (Fr v)} {r : A →ₐ[C] C}
  {ν n : Type} [Fintype ν] [DecidableEq ν] [Fintype n] [DecidableEq n]

variable (p r) in
theorem lin_r : Blk.IsLin p (r : A →+* C) := fun a => (r.restrictScalars (PadicAlgCl p)).commutes a

variable (r) in
abbrev down {K : PField p} (δ : Kˣ →ₜ* Aˣ) : Kˣ →ₜ* Cˣ := Blk.push (r : A →+* C) r.toLinearMap.continuous_of_finiteDimensional δ

variable (r) in
theorem spec_r {K : PField p} (δ : Kˣ →ₜ* Aˣ) (φ : Kˣ →ₜ* G) (χ : Chars G C) : Spec (r : A →+* C) (twist δ φ χ) (twist (down r δ) φ χ) :=
  ⟨(lin_r p r).isHom r.toLinearMap.continuous_of_finiteDimensional, fun u => by
    rw [Blk.twist_apply, map_mul]; exact congrArg (r (δ u) * ·) (r.commutes _)⟩

variable (r) in
def Under {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Frame K) (k : Emb p K → ℕ) {δ : Kˣ →ₜ* Aˣ} (x : H δ) (y : K.fixingSubgroup → C) : Prop :=
  ∀ η γ (sp : Spec (r : A →+* C) δ η) (sh : Shift k η γ), F.shift sh (sp.map x) = ofGal _ fun g _ => y g

variable (K ν) in
abbrev HalfBlockIndex : Type := Σ b : V × ν, Fin (half (K b.1))

variable (π : ∀ v, (K v).fixingSubgroup →ₜ* G) (τ : V → ν ≃ Fin N) (ψ : ∀ b : V × ν, (K b.1).fixingSubgroup →ₜ* Cˣ)
  (k : ∀ b : V × ν, Emb p (K b.1) → ℕ) (z : Chars G C → ∀ δ : Blocks N A K, Multi δ) (B : Chars G C → Matrix n (n ⊕ HalfBlockIndex K ν) C)
  (row : Chars G C → ∀ b : V × ν, (K b.1).fixingSubgroup → n ⊕ HalfBlockIndex K ν → C) (e : Chars G C → C) (o : ∀ v, (K v).fixingSubgroup)

variable (r β E Bd) in
structure Hyp : Prop where
  dense : Crys.Kur.Dense C β (fun v => onUnits (π v)) E
  shift : ∀ b : V × ν, Shift (k b) (down r (β b.1 (τ b.1 b.2))) (onUnits (ψ b))
  alt : ∀ χ δ, Alt (z χ δ)
  reg : Crys.Kur.IsReg fun χ => z χ (blk β (fun v => onUnits (π v)) χ)
  hol_B : ∀ i j, Hol (B · i j)
  hol_row : ∀ b s j, Hol (row · b s j)
  rowMemCocycles : ∀ χ x, B χ *ᵥ x = 0 → ∀ b, (row χ b · ⬝ᵥ x) ∈ coc 1 (onG (ψ b) (π b.1) χ)
  hol_e : HolOn {χ | ∀ b, Off (onK (ψ b) (π b.1) χ)} e
  e_ne : ∀ χ, (∀ b, Off (onK (ψ b) (π b.1) χ)) → e χ ≠ 0
  near : ∀ᶠ χ in E.near C, ∃ W : ∀ b : V × ν, Emb p (K b.1) → n ⊕ HalfBlockIndex K ν → C,
    (∀ x, B χ *ᵥ x = 0 → ∀ b, ofGal _ (fun s _ => row χ b s ⬝ᵥ x) = ∑ σ, (W b σ ⬝ᵥ x) • (Bd b.1).h (onK (ψ b) (π b.1) χ) σ) ∧
    ∏ t, r (z χ _ (hPos Bd t (blk β (fun v => onUnits (π v)) χ))) = (∏ b, wtPoly (onK (ψ b) (π b.1) χ) (k b)) *
      (e χ * ∏ t, ((B χ).fromRows (.of fun k : HalfBlockIndex K ν => W k.1 (enum _ t k.2))).det)

variable (β) in
def dom : Set (Chars G C) := {χ | NoColl (blk β (fun v => onUnits (π v)) χ) ∧ ∀ b, onG (ψ b) (π b.1) χ (o b.1) ≠ 1}

namespace Hyp
variable {π τ ψ k z B row e o} (h : Hyp β E Bd r π τ ψ k z B row e) {χ : Chars G C} {U : Set (Chars G C)}
include h

theorem off (m : χ ∈ dom β π ψ o) (b) : Off (onK (ψ b) (π b.1) χ) :=
  off_gal (isGal _ _ χ) (m.2 b) (shift_twist (h.shift b) _ χ) ((m.1 _ _).map (spec_r r _ _ χ) (lin_r p r)).2

theorem isOpen (hU : Affinoid U) (mem : χ ∈ U) (m : χ ∈ dom β π ψ o) : dom β π ψ o ∈ zariskiNhdsChar hU χ := by
  choose s hs _ using fun a : Slot N K => (Blk.isFam_twist hU (β a.1 a.2.1) (onUnits (π a.1))).exists_sec h.dense.odd mem (m.1 _ _).2 0
  obtain ⟨g, a, b, c, -⟩ := h.reg U hU χ mem m.1 (fun χ a => s a χ) hs
  exact Eventually.and ⟨g, a, b, c⟩ (eventually_all.2 fun b => zariski_eventually_onG_ne_one _ _ hU (m.2 b))

def m (χ : Chars G C) (b : V × ν) : H (twist (β b.1 (τ b.1 b.2)) (onUnits (π b.1)) χ) →ₛₗ[(r : A →+* C)] H (onK (ψ b) (π b.1) χ) :=
  ((Fr b.1).shift (shift_twist (h.shift b) _ χ)).comp (spec_r r _ _ χ).map

variable (q : ∀ (b : V × ν) (χ : Chars G C), H (onK (ψ b) (π b.1) χ) →ₗ[C] Fin (half (K b.1)) ⊕ Fin (half (K b.1)) → C)
  (L : Chars G C → ∀ b : V × ν, Matrix (Fin (half (K b.1)) ⊕ Fin (half (K b.1))) (n ⊕ HalfBlockIndex K ν) C)

def xi (χ : Chars G C) (x : Position (blk β (fun v => onUnits (π v)) χ)) : C :=
  SelmerBlockDeterminant (B χ) (L χ) fun b => .of fun i j => q b χ (h.m χ b (x ⟨b.1, τ b.1 b.2, j⟩)) i

theorem res_xi (χ) : Res r (h.xi q L χ) := by
  obtain ⟨w, i, e⟩ := exists_alt (B χ) (L χ)
  rw [show h.xi q L χ = fun x => w fun k => i k.1 (q k.1 χ (h.m χ k.1 (x ⟨k.1.1, τ k.1.1 k.1.2, k.2⟩))) from funext fun _ => e _]
  refine ⟨semi_comp (M := fun a : Slot N K => H (blk β (fun v => onUnits (π v)) χ a.1 a.2.1)) w (fun k => ⟨k.1.1, τ k.1.1 k.1.2, k.2⟩)
    (bijective_iff_has_inverse.2 ⟨fun a => ⟨(a.1, (τ a.1).symm a.2.1), a.2.2⟩, fun ⟨⟨_, _⟩, _⟩ => by simp, fun _ => by simp⟩)
    fun k => (i k.1 ∘ₗ q k.1 χ).comp (h.m χ k.1), fun x v a j j' ne eq => ?_⟩
  obtain ⟨a, rfl⟩ := (τ v).surjective a
  exact w.map_eq_zero_of_eq _ (i := ⟨(v, a), j⟩) (j := ⟨(v, a), j'⟩) (congrArg (fun y => i (v, a) (q (v, a) χ (h.m χ (v, a) y))) eq) (by simpa)

set_option maxHeartbeats 800000 in
theorem sq_eq (hL : ∀ b i j, Hol (L · b i j))
    (hq : ∀ U, Affinoid U → ∀ χ ∈ U, χ ∈ dom β π ψ o → ∀ b (x : ∀ ξ, H (onK (ψ b) (π b.1) ξ)), IsSec (monomials G C) U x →
      ∀ i, Reg U χ fun ξ => q b ξ (x ξ) i)
    (qL : ∀ χ ∈ dom β π ψ o, ∀ x, B χ *ᵥ x = 0 → ∀ b, L χ b *ᵥ x = q b χ (ofGal _ fun s _ => row χ b s ⬝ᵥ x)) :
    ∃ u : Chars G C → C, ∀ χ ∈ dom β π ψ o, (∀ U, Affinoid U → χ ∈ U → Reg U χ u) ∧
      ((∀ b, wtPoly (onK (ψ b) (π b.1) χ) (k b) ≠ 0) → (∀ b, Injective (q b χ)) → u χ ≠ 0) ∧ ∀ x, u χ * r (z χ _ x) ^ 2 = h.xi q L χ x ^ 2 := by
  have d := h.dense
  choose t t1 t2 t3 using fun b : V × ν => exists_tau d.odd (Bd b.1) d.full (d.isLocal b.1) (h.shift b) (q b)
  let u (χ) := sgn C (fun b : V × ν => Fin (half (K b.1))) * (∏ b, t b χ) / e χ
  have reg (χ) (m : χ ∈ dom β π ψ o) (U) (hU : Affinoid U) (mem : χ ∈ U) : Reg U χ u := by
    obtain ⟨f, g, a, b, c, k⟩ := h.hol_e U hU χ ⟨h.off m, mem⟩
    obtain ⟨w, w1, w2, w3⟩ := h.isOpen hU mem m
    have : Reg U χ e := .of_mul hU (.of_approx b) c (.of_approx a) ⟨w, w1, w2, fun ξ m n => (k ξ ⟨h.off (w3 ξ m n), m⟩).symm.trans (mul_comm _ _)⟩
    exact .of_mul hU this (h.e_ne χ (h.off m)) ((Reg.of_approx (.const _)).mul hU (.prod hU .univ fun b =>
      t1 b U hU χ mem (h.off m b) (hq U hU χ mem m b))) ⟨w, w1, w2, fun ξ m n => (div_mul_cancel₀ _ (h.e_ne ξ (h.off (w3 ξ m n)))).symm⟩
  refine ⟨u, fun χ m => ⟨reg χ m, fun w i => div_ne_zero (mul_ne_zero sgn_ne (Finset.prod_ne_zero_iff.2 fun b _ =>
    t2 b χ (h.off m b) ((m.1 _ _).map (spec_r r _ _ χ) (lin_r p r)) (w b) (i b))) (h.e_ne χ (h.off m)), fun x => ?_⟩⟩
  have h1 : ResOn r (dom β π ψ o) u fun χ x => r (z χ (blk β (fun v => onUnits (π v)) χ) x) :=
    ⟨fun χ => res_of (h.alt χ _), fun U hU χ mem m => ⟨reg χ m U hU mem, fun s hs =>
      let ⟨g, a, b, _, c⟩ := h.reg U hU χ mem m.1 s hs
      ⟨g, a, b, (c.unif.map r.toLinearMap.toContinuousLinearMap).approx.congr fun _ _ => by simp⟩⟩⟩
  have h2 : ResOn r (dom β π ψ o) (fun _ => 1) (h.xi q L) := by
    refine ⟨h.res_xi q L, fun U hU χ mem m => ⟨.of_approx (.const _), fun s hs => .det hU fun i j => ?_⟩⟩
    simp only [Matrix.submatrix_apply, id]
    rcases j with j | ⟨b, j⟩ <;> rcases rowEquiv _ _ i with i | ⟨b', i⟩
    · exact .of_hol hU (h.hol_B i j)
    · exact .of_hol hU (hL b' i j)
    · exact .of_approx (.const 0)
    simp only [Matrix.fromBlocks_apply₂₂]
    rcases eq_or_ne b' b with rfl | ne
    · simp only [Matrix.blockDiagonal'_apply_eq]
      exact hq U hU χ mem m b' _ (((hs ⟨b'.1, τ b'.1 b'.2, j⟩).map r (spec_r r _ _)).shift _ (shift_twist (h.shift b') _)) i
    · simp only [Matrix.blockDiagonal'_apply_ne _ _ _ ne]; exact .of_approx (.const 0)
  refine (h1.sq_eq (Bd := Bd) h2 d (fun U hU χ => h.isOpen hU) (fun _ m => m.1) ?_ m x).trans (one_mul _)
  filter_upwards [h.near, eventually_all.2 t3, eventually_all.2 fun b : V × ν =>
    near_twist (C := C) (d.isLocal b.1) (β b.1 (τ b.1 b.2)) (Bd b.1).c] with χ ⟨W, w1, w2⟩ t3 nr m
  choose M₀ M₁ a0 a1 dt using t3
  have ex (t : Bool) : h.xi q L χ (hPos Bd t _) = SelmerBlockDeterminant (B χ) (L χ) fun b => .of fun i j =>
      q b χ ((Fr b.1).shift (shift_twist (h.shift b) (onUnits (π b.1)) χ) ((Bd b.1).h _ (enum (K b.1) t j))) i := by
    have mp (b : V × ν) := (Bd b.1).map_h (spec_r r _ _ χ) (nr b).1
    simp only [xi, Hyp.m, hPos, LinearMap.comp_apply, mp]
  have mul (X) := Xi_mul (B χ) (L χ) (fun b => .of fun i => W b (sides _ i)) X (fun b => .of fun i j => q b χ ((Bd b.1).h _ (sides _ j)) i)
    fun x hx b => funext fun i => by
      rw [qL χ m x hx, w1 x hx, ← (sides _).sum_comp, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ _ => by rw [LinearMap.map_smul]; exact mul_comm _ _
  have dt := Fintype.prod_congr _ _ dt
  simp only [Finset.prod_mul_distrib] at dt
  rw [w2, Fintype.prod_bool, Fintype.prod_bool, ex, ex, funext a0, funext a1, mul, mul, Xi_inl, Xi_inr]
  have key {s T e P N M₀ M₁ a b : C} (ne : e ≠ 0) (h : N * N * (M₀ * M₁) = P * T) :
      s * T / e * (P * (e * (a * b))) = 1 * (N * (b * M₁) * (N * (s * (a * M₀)))) := by
    field_simp; linear_combination (-s * a * b) * h
  exact key (h.e_ne χ (h.off m)) dt

set_option maxHeartbeats 800000 in
theorem main (hδ : δ = blk β (fun v => onUnits (π v)) χ) (off : NoColl δ) {θ : ∀ b : V × ν, (K b.1).fixingSubgroup → C} (hθ : θ = fun b => onG (ψ b) (π b.1) χ)
    (ne : ∀ b, θ b (o b.1) ≠ 1) (x : Position δ) (y : ∀ k : HalfBlockIndex K ν, (K k.1.1).fixingSubgroup → C) (mem : ∀ k, y k ∈ Crys.coc (o k.1.1) (θ k.1))
    (und : ∀ b j, Under r (Fr b.1) (k b) (x ⟨b.1, τ b.1 b.2, j⟩) (y ⟨b, j⟩)) (ind : ∀ b, LinearIndependent C (M := (K b.1).fixingSubgroup → C) fun j => y ⟨b, j⟩) :
    ∃ (c : ∀ k : HalfBlockIndex K ν, (K k.1.1).fixingSubgroup →₀ C) (u : Chars G C → C), (∀ k, ∀ s ∈ (c k).support, s ∈ commutator (K k.1.1).fixingSubgroup) ∧
      (∀ b : V × ν, ∀ w ∈ Crys.coc (o b.1) (θ b), (∀ j, Finsupp.linearCombination C w (c ⟨b, j⟩) = 0) ↔ w ∈ Submodule.span C (.range fun j => y ⟨b, j⟩)) ∧
      (∀ U, Affinoid U → χ ∈ U → Reg U χ u) ∧ ((∀ b, wtPoly (onK (ψ b) (π b.1) χ) (k b) ≠ 0) → u χ ≠ 0) ∧
      ∀ ξ : Chars G C, (∀ v s, χ (π v s) = ξ (π v s)) →
        u ξ * r (z ξ δ x) ^ 2 = ((B ξ).fromRows (.of fun k : HalfBlockIndex K ν => Finsupp.linearCombination C (row ξ k.1) (c k))).det ^ 2 := by
  subst hθ
  have m : χ ∈ dom β π ψ o := ⟨hδ ▸ off, ne⟩
  have gal (b : V × ν) (χ : Chars G C) := isGal (ψ b) (π b.1) χ
  let eqv (b) := LinearEquiv.ofBijective _ (cls_bijective (gal b χ) (ne b))
  have bs (b) := (((h.off m b).nonempty_basis h.dense.odd).some.map (eqv b).symm).reindex (sides _).symm
  have fin (b) := Module.Finite.of_basis (bs b)
  choose c c1 c2 c3 using fun b : V × ν => exists_forms (m := half (K b.1)) ((Module.finrank_eq_card_basis (bs b)).trans (by simp))
    (.funLeft C C (⁅o b.1, ·⁆) ∘ₗ Submodule.subtype _ : _ →ₗ[C] (K b.1).fixingSubgroup → C)
    ((injective_iff_map_eq_zero _).2 fun w e => Subtype.ext <| funext fun g => by
      have := (cocycle_commutator₃ (gal b χ) w.2 (o b.1) g).symm.trans (congrFun e g)
      rw [w.2.2.1, mul_zero, sub_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (ne b)))
    (y := fun j => ⟨y ⟨b, j⟩, mem ⟨b, j⟩⟩) (.of_comp (Submodule.subtype _) (ind b))
  obtain ⟨q, hq⟩ : ∃ q : ∀ (b : V × ν) (χ : Chars G C), H (onK (ψ b) (π b.1) χ) →ₗ[C] Fin (half (K b.1)) ⊕ Fin (half (K b.1)) → C,
      ∀ b χ x i, q b χ x i = Finsupp.linearCombination C (commutatorValues₂ _ (onG (ψ b) (π b.1) χ) (o b.1) x) (c b i) :=
    ⟨fun b χ => .pi fun i => (c b i).sum fun g a => a • (.proj g ∘ₗ commutatorValues₂ _ (onG (ψ b) (π b.1) χ) (o b.1)), by simp [Finsupp.linearCombination_apply]⟩
  obtain ⟨u, hu⟩ := h.sq_eq (o := o) q (fun χ b => .of fun i j => Finsupp.linearCombination C (fun g => row χ b ⁅o b.1, g⁆ j) (c b i))
    (fun b i j => Hol.sum _ fun g _ => (Hol.const (c b i g)).mul (h.hol_row b _ j))
    (fun U hU χ mem m b x hx i => by
      simp only [hq]; exact Reg.sum hU _ fun g => (Reg.of_approx (.const (c b i g))).mul hU (reg_com_of_isSec _ _ hU mem (m.2 b) hx g))
    fun χ m x hx b => funext fun i => by
      rw [hq, com_ofGal_eq_commutator (gal b χ) (m.2 b) 1 _ (h.rowMemCocycles χ x hx b)]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
  refine ⟨fun k => (c k.1 (.inl k.2)).mapDomain (⁅o k.1.1, ·⁆), u, fun k s hs => ?_, fun b w hw => ?_, (hu χ m).1,
    fun w => (hu χ m).2.1 w fun b => (injective_iff_map_eq_zero _).2 fun x e => ?_, fun ξ eq => ?_⟩
  · classical
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs)
    exact Subgroup.commutator_mem_commutator trivial trivial
  · simp only [Finsupp.linearCombination_mapDomain]
    refine (c1 b ⟨w, hw⟩).trans ?_
    rw [← Submodule.apply_mem_span_image_iff_mem_span (Submodule.injective_subtype _), ← Set.range_comp]; rfl
  · obtain ⟨w, rfl⟩ := (cls_bijective (gal b χ) (ne b)).2 x
    rw [c3 b w fun i => ?_, LinearMap.map_zero]
    exact (congrArg (Finsupp.linearCombination C · (c b i)) (com_ofGal_eq_commutator (gal b χ) (ne b) _ _ w.2)).symm.trans ((hq ..).symm.trans (congrFun e i))
  obtain rfl : δ = blk β (fun v => onUnits (π v)) ξ := hδ.trans (Crys.Kur.blk_eq fun v _ => eq v _)
  have eg (b : V × ν) : onG (ψ b) (π b.1) χ = onG (ψ b) (π b.1) ξ := funext fun g => by simp only [onG, eq]
  have m' : ξ ∈ dom β π ψ o := ⟨off, fun b => eg b ▸ m.2 b⟩
  have : (fun b => Matrix.of fun i j => q b ξ (h.m ξ b (x ⟨b.1, τ b.1 b.2, j⟩)) i) = fun b => Matrix.fromRows 0 1 := funext₃ fun b i j => by
    rw [Matrix.of_apply, hq, show h.m ξ b (x ⟨b.1, τ b.1 b.2, j⟩) = _ from und b j _ _ _ _,
      com_ofGal_eq_commutator (gal b ξ) (m'.2 b) (o b.1) _ (by rw [← eg]; exact mem ⟨b, j⟩)]
    exact c2 b i j
  rw [(hu ξ m').2.2, xi, this, Xi_inr]
  simp only [Matrix.det_one, Finset.prod_const_one, mul_one, Finsupp.linearCombination_mapDomain]
  congr 4; ext k j; simp [Finsupp.linearCombination_apply, Finsupp.sum]

end Hyp
end ArtinSoluble.L.Multivectors.SeedGaloisForm
