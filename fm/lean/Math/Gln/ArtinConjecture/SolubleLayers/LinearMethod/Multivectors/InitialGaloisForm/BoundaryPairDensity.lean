import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.InitialGaloisForm.CommutatorCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.InitialGaloisForm.SelmerDeterminantPolynomial
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Kurihara.LeadingTermRelations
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

section
variable {ι : Type} [DecidableEq ι]

variable (r) in
structure Semi {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)] (f : (∀ i, M i) → C) : Prop where
  add : ∀ x i y y', f (update x i (y + y')) = f (update x i y) + f (update x i y')
  smul : ∀ x i (c : A) y, f (update x i (c • y)) = r c * f (update x i y)

theorem Semi.exists_mul {M : ι ⊕ ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)] {f : (∀ i, M (.inl i)) → C}
    {g : (∀ i, M (.inr i)) → C} (hf : Semi r f) (hg : Semi r g) {s : A} (hs : ∀ x, x * s = r x • s) (u : C) :
    ∃ z : MultilinearMap A M A, ∀ x, z x = (u * (f (fun i => x (.inl i)) * g fun i => x (.inr i))) • s := by
  refine ⟨.mk' (fun x => (u * (f (fun i => x (.inl i)) * g fun i => x (.inr i))) • s) ?_ ?_, fun _ => rfl⟩ <;> rintro x (i | i) a b <;>
    simp only [Sum.update_inl_apply_inl', Sum.update_inr_apply_inr', update_of_ne Sum.inl_ne_inr, update_of_ne Sum.inr_ne_inl,
      smul_eq_mul, mul_smul_comm, hs, smul_smul, ← add_smul] <;> congr 1
  · rw [hf.add]; ring
  · rw [hg.add]; ring
  · rw [hf.smul]; ring
  · rw [hg.smul]; ring

theorem semi_comp {κ W : Type} [DecidableEq κ] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)] [AddCommGroup W] [Module C W]
    (w : W [⋀^κ]→ₗ[C] C) (e : κ → ι) (he : Bijective e) (l : ∀ k, M (e k) →ₛₗ[(r : A →+* C)] W) :
    Semi r fun x : ∀ i, M i => w fun k => l k (x (e k)) := by
  have up (x : ∀ i, M i) (k y) : (fun j => l j (update x (e k) y (e j))) = update (fun j => l j (x (e j))) k (l k y) := by
    funext j; rcases eq_or_ne j k with rfl | h
    · simp
    · simp [h, he.1.ne h]
  constructor <;> refine fun x => he.2.forall.2 fun k a b => ?_ <;> simp [up]
end

variable (r) in
structure Res (f : Position δ → C) : Prop where
  semi : Semi r f
  alt : ∀ (x : Position δ) v i j j', j ≠ j' → x ⟨v, i, j⟩ = x ⟨v, i, j'⟩ → f x = 0

theorem res_of {z : Multi δ} (h : Alt z) : Res r fun x => r (z x) :=
  ⟨⟨fun _ _ _ _ => by rw [z.map_update_add, map_add], fun _ _ _ _ => by rw [z.map_update_smul, smul_eq_mul, map_mul]⟩,
    fun x v i j k a b => by rw [h x v i j k a b, map_zero]⟩

variable (r) in
theorem exists_res_mul {t} {x : Position δ} (h : InHalf Bd t x) : ∃ u : C, ∀ f, Res r f → f x = u * f (hPos Bd t δ) := by
  obtain ⟨s, ne, hs⟩ := exists_socle r
  obtain ⟨u, hu⟩ := h.exists_mul
  refine ⟨r u, fun f hf => smul_left_injective C ne ?_⟩
  have e (u : A) (y : C) : u * y • s = (r u * y) • s := by rw [mul_smul_comm, hs, smul_smul, mul_comm]
  exact (hu (.mk' (f · • s) (fun _ _ _ _ => by rw [hf.1.add, add_smul]) fun _ _ _ _ => by rw [hf.1.smul, ← e]; rfl)
    fun x v i j k a b => show f x • s = 0 by rw [hf.alt x v i j k a b, zero_smul]).trans (e _ _)

variable {loc : ∀ v, (K v)ˣ →ₜ* G} {Z : Set (Chars G C)} {u e : Chars G C → C} {f g : ∀ χ : Chars G C, Position (blk β loc χ) → C}

variable (r Z u f) in
structure ResOn : Prop where
  res : ∀ χ, Res r (f χ)
  reg : ∀ U, Affinoid U → ∀ χ ∈ U, χ ∈ Z → Reg U χ u ∧
    ∀ s : ∀ χ, Position (blk β loc χ), (∀ a, IsSec (monomials G C) U (s · a)) → Reg U χ fun ψ => f ψ (s ψ)

theorem ResOn.sq_eq (hf : ResOn r Z u f) (hg : ResOn r Z e g) (d : Crys.Kur.Dense C β loc E)
    (op : ∀ U (hU : Affinoid U), ∀ χ ∈ U, χ ∈ Z → Z ∈ zariskiNhdsChar hU χ) (off : ∀ χ ∈ Z, NoColl (blk β loc χ))
    (h : ∀ᶠ χ in E.near C, χ ∈ Z → u χ * ∏ t, f χ (hPos Bd t _) = e χ * ∏ t, g χ (hPos Bd t _)) {χ} (m : χ ∈ Z) (x) :
    u χ * f χ x ^ 2 = e χ * g χ x ^ 2 := by
  obtain ⟨s, ne, hs⟩ := exists_socle r
  let j (t) (a : Slot N K) : Σ v, Fin N × Emb p (K v) := ⟨a.1, a.2.1, enum _ t a.2.2⟩
  let J := Sum.elim (j true) (j false)
  have poly {u} {f : ∀ χ : Chars G C, Position (blk β loc χ) → C} (hf : ResOn r Z u f) :
      Blk.PolyOn (fun a : Σ v, Fin N × Emb p (K v) => twist (C := C) (β a.1 a.2.1) (loc a.1)) Z
        fun χ x => (u χ * (f χ (fun a => x (j true a)) * f χ fun a => x (j false a))) • s := by
    choose z hz using fun χ : Chars G C => Semi.exists_mul (M := fun b => H (twist (β (J b).1 (J b).2.1) (loc (J b).1) χ))
      (f := f χ) (g := f χ) (hf.res χ).1 (hf.res χ).1 hs (u χ)
    have := Blk.polyOn_multilinear (δ := fun a : Σ v, Fin N × Emb p (K v) => twist (C := C) (β a.1 a.2.1) (loc a.1)) (Z := Z)
      d.odd J (fun _ _ u => Blk.isFam_twist u _ _) z (fun χ m _ => off χ m _ _) fun U hU χ m x hx => by
        obtain ⟨a, b⟩ := hf.reg U hU χ m.2 m.1
        obtain ⟨g, g1, g2, g3⟩ := a.mul hU ((b (fun χ a => x (.inl a) χ) fun a => hx (.inl a)).mul hU (b (fun χ a => x (.inr a) χ) fun a => hx (.inr a)))
        obtain ⟨o, o1, o2, o3⟩ := op U hU χ m.2 m.1
        exact ⟨_, _, o1.mul hU g1, (o1.mul hU g3).smul hU (.const s), mul_ne_zero o2 g2, fun ψ m n =>
          ⟨o3 ψ m (left_ne_zero_of_mul n), by rw [hz, smul_smul, mul_assoc]⟩⟩
    simp only [hz] at this
    exact this
  let σ (v) := Equiv.ofBijective _ (enum_bijective (K v)).1
  have := Blk.density_bd d.odd (fun v => (Bd v).toBd₀) d.full d.distinct d.isLocal ((poly hf).sub (poly hg)) (h.mono fun χ h m x hx => by
    choose c hc using fun t => exists_res_mul r (Bd := Bd) (δ := blk β loc χ) (t := t) (x := fun a => x (j t a)) fun a => by
      simpa only [(enum_bijective _).2] using hx ⟨a.1, a.2.1, enum _ t a.2.2⟩
    simp only [Fintype.prod_bool] at h
    rw [sub_eq_zero, hc true _ (hf.res χ), hc false _ (hf.res χ), hc true _ (hg.res χ), hc false _ (hg.res χ)]
    congr 1; linear_combination c true * c false * h m) χ m (off χ m) fun a => x ⟨a.1, a.2.1, ((σ a.1).symm a.2.2).2⟩
  have eq (t) : (fun a => x ⟨a.1, a.2.1, ((σ a.1).symm (enum _ t a.2.2)).2⟩ : Position (blk β loc χ)) = x := funext fun a =>
    congrArg (β := H (blk β loc χ a.1 a.2.1)) (fun j : Bool × _ => x ⟨a.1, a.2.1, j.2⟩) ((σ a.1).symm_apply_apply (t, a.2.2))
  have := smul_left_injective C ne (sub_eq_zero.1 this)
  simp only [j] at this
  rwa [eq, eq, ← sq, ← sq] at this

end ArtinSoluble.L.Multivectors.SeedGaloisForm
