import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.HyperplanesGeneralPosition
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.KernelDefs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
open Matrix Filter Topology
namespace ArtinSoluble.L.Op.Ker
set_option linter.unusedSectionVars false
open C.Rec Loc
open Z.K (cob herm Frac gauss push)
variable {p : ℕ} [hp : Fact p.Prime] {k J I : Type} [Field k] [NumberField k] [Fintype J] [DecidableEq J]
  {Γ A : Type} [Group Γ] [MulAction Γ I] [AddCommGroup A] [DistribMulAction Γ A] {𝔠 : Cut p} {ρ : Γ →* GL J k}
  {U : I → Submodule k (J → k)} {f g : List I → ((J → k) → ℤ) → A} {t t' : List I} {φ : (J → k) → ℤ} {r : ℕ}

@[simp] theorem length_tup_eq_card (u : J → I) : (tup u).length = Fintype.card J := List.length_ofFn
theorem map_tup_eq_tup_comp {I' : Type} (v : I → I') (u : J → I) : (tup u).map v = tup (v ∘ u) := List.map_ofFn

theorem mem_tuple_iff {u : J → I} {i} : i ∈ tup u ↔ ∃ j, u j = i := by
  rw [tup, List.mem_ofFn, (Fintype.equivFin J).symm.surjective.exists]

theorem subs_tup_eq_range (u : J → I) : subs U (tup u) = Set.range fun j => U (u j) := by ext; simp [subs, mem_tuple_iff]
theorem subs_map_eq_subs_comp {I' : Type} (v : I' → I) (t : List I') : subs U (t.map v) = subs (fun i => U (v i)) t := by ext; simp [subs]

variable (J) in
theorem length_ne_card_or_eq_tup (t : List I) : t.length ≠ Fintype.card J ∨ ∃ u : J → I, t = tup u := (ne_or_eq _ _).imp_right fun h =>
  (Z.K.exists_ofFn h).elim fun v e => ⟨v ∘ Fintype.equivFin J, by simpa [tup]⟩

def ofTup (F : (J → I) → A) : List I → A := Function.extend tup F 0

@[simp] theorem ofTup_apply_tup (F : (J → I) → A) (u) : ofTup F (tup u) = F u :=
  (List.ofFn_injective.comp (Fintype.equivFin J).symm.surjective.injective_comp_right).extend_apply F 0 u

theorem ofTup_ne (h : t.length ≠ Fintype.card J) (F : (J → I) → A) : ofTup F t = 0 :=
  Function.extend_apply' _ _ _ fun ⟨u, e⟩ => h (e ▸ length_tup_eq_card u)

theorem cob_eq_zero {c : List I → A} (h : ∀ s ⊆ t, s.length + 1 = t.length → c s = 0) : cob c t = 0 :=
  (Z.K.cob_congr h).trans Z.K.cob_zero

theorem face (h : Good 𝔠 (subs U t) φ) (e : t' ⊆ t) : Good 𝔠 (subs U t') φ := h.mono le_rfl (Set.image_mono fun _ h => e h)

def lequiv (γ : GL J k) : (J → k) ≃ₗ[k] J → k := γ.toLin.toLinearEquiv

theorem map_eq_iff {γ : GL J k} {V W : Submodule k (J → k)} : V.map γ.val.mulVecLin = W ↔ V = W.comap γ.val.mulVecLin :=
  (Submodule.orderIsoMapComap (lequiv γ)).toEquiv.eq_symm_apply.symm

theorem good_comp {𝒰} (h : Good 𝔠 𝒰 φ) (γ : GL J k) : Good 𝔠 (Submodule.comap γ.val.mulVecLin '' 𝒰) (φ ∘ γ.val.mulVec) :=
  h.comp (lequiv γ)

variable (ρ U) in
def Moves : Prop := ∀ γ i, U (γ • i) = (U i).map (ρ γ).val.mulVecLin

theorem Moves.good (hU : Moves ρ U) {γ : Γ} (h : Good 𝔠 (subs U (t.map (γ • ·))) φ) : Good 𝔠 (subs U t) (φ ∘ (ρ γ).val.mulVec) := by
  have := good_comp h (ρ γ)
  rwa [subs_map_eq_subs_comp, subs, Set.image_image, ← funext fun i => map_eq_iff.1 (hU γ i).symm] at this

theorem Moves.bot (hU : Moves ρ U) (γ : Γ) : sInf (subs U (t.map (γ • ·))) = ⊥ ↔ sInf (subs U t) = ⊥ := by
  rw [← map_eq_bot_iff (Submodule.orderIsoMapComap (lequiv (ρ γ))) (a := sInf (subs U t)), map_sInf, subs_map_eq_subs_comp, subs, subs,
    Set.image_image, funext (hU γ)]
  rfl

open Classical in
variable (U r f) in
def trunc (t : List I) : ((J → k) → ℤ) → A := if t.length = r ∧ sInf (subs U t) = ⊥ then f t else 0

variable (𝔠 ρ U f) in
structure Eqv : Prop where
  add : ∀ t φ ψ, Good 𝔠 (subs U t) φ → Good 𝔠 (subs U t) ψ → f t (φ + ψ) = f t φ + f t ψ
  smul : ∀ (γ : Γ) t φ, Good 𝔠 (subs U (t.map (γ • ·))) φ → f (t.map (γ • ·)) φ = γ • f t (φ ∘ (ρ γ).val.mulVec)
  rel : ∀ t φ, Good 𝔠 (subs U t) φ → sInf (subs U t) ≠ ⊥ → f t φ = 0

namespace Eqv

theorem ofTup {F : (J → I) → ((J → k) → ℤ) → A}
    (add : ∀ u φ ψ, Good 𝔠 (Set.range fun j => U (u j)) φ → Good 𝔠 (Set.range fun j => U (u j)) ψ → F u (φ + ψ) = F u φ + F u ψ)
    (smul : ∀ (γ : Γ) (u : J → I) φ, Good 𝔠 (Set.range fun j => U (γ • u j)) φ → F (γ • u ·) φ = γ • F u (φ ∘ (ρ γ).val.mulVec))
    (rel : ∀ u φ, ⨅ j, U (u j) ≠ ⊥ → F u φ = 0) : Eqv 𝔠 ρ U fun t φ => ofTup (F · φ) t := by
  refine ⟨fun t => ?_, fun γ t => ?_, fun t => ?_⟩ <;> obtain h | ⟨u, rfl⟩ := length_ne_card_or_eq_tup J t
  · simp [ofTup_ne h]
  · simpa only [subs_tup_eq_range, ofTup_apply_tup] using add u
  · simp [ofTup_ne, h]
  · simp only [map_tup_eq_tup_comp, subs_tup_eq_range, ofTup_apply_tup]; exact smul γ u
  · simp [ofTup_ne h]
  · simp only [subs_tup_eq_range, ofTup_apply_tup]; exact fun φ _ => rel u φ

theorem sub (h : Eqv 𝔠 ρ U f) (h' : Eqv 𝔠 ρ U g) : Eqv 𝔠 ρ U fun t φ => f t φ - g t φ where
  add t φ ψ a b := by rw [h.add t φ ψ a b, h'.add t φ ψ a b, add_sub_add_comm]
  smul γ t φ a := by rw [h.smul γ t φ a, h'.smul γ t φ a, smul_sub]
  rel t φ a b := by rw [h.rel t φ a b, h'.rel t φ a b, sub_self]

theorem d (h : Eqv 𝔠 ρ U f) : Eqv 𝔠 ρ U fun t φ => cob (f · φ) t where
  add t φ ψ a b := (Z.K.cob_congr fun s e _ => h.add s φ ψ (face a e) (face b e)).trans Z.K.cob_add
  smul γ t φ a := by
    rw [Z.K.cob_map, ← Z.K.cob_smul]
    exact Z.K.cob_congr fun s e _ => h.smul γ s φ (face a (List.map_subset _ e))
  rel t φ a b := cob_eq_zero fun s e _ => h.rel s φ (face a e) (ne_bot_of_le_ne_bot b (sInf_le_sInf (Set.image_mono fun _ h => e h)))

theorem trunc_eq (h : Eqv 𝔠 ρ U f) (a : Good 𝔠 (subs U t) φ) (e : t.length = r) : trunc U f r t φ = f t φ := by
  by_cases b : sInf (subs U t) = ⊥
  exacts [by simp [trunc, e, b], by simp [trunc, b, h.rel t φ a b]]

theorem cob_trunc (h : Eqv 𝔠 ρ U f) (a : Good 𝔠 (subs U t) φ) :
    cob (trunc U f r · φ) t = if t.length = r + 1 then cob (f · φ) t else 0 := by
  split_ifs
  · exact Z.K.cob_congr fun s e _ => h.trunc_eq (face a e) (by omega)
  · exact cob_eq_zero fun s _ _ => by simp [trunc, show s.length ≠ r by omega]

theorem trunc (h : Eqv 𝔠 ρ U f) (hU : Moves ρ U) (r : ℕ) : Eqv 𝔠 ρ U (trunc U f r) where
  add t φ ψ a b := by unfold Ker.trunc; split_ifs <;> simp [h.add t φ ψ a b]
  smul γ t φ a := by simp only [Ker.trunc, List.length_map, hU.bot]; split_ifs <;> simp [h.smul γ t φ a]
  rel t φ a b := by simp [Ker.trunc, b]

end Eqv

def kr (χ : J → k) : Submodule k (J → k) := LinearMap.ker (dotProductEquiv k J χ)

@[simp] theorem mem_ker_dotProduct {χ x : J → k} : x ∈ kr χ ↔ χ ⬝ᵥ x = 0 := Iff.rfl
theorem comap_ker_dotProduct (χ : J → k) (B : Matrix J J k) : (kr χ).comap B.mulVecLin = kr (χ ᵥ* B) := by ext; simp [dotProduct_mulVec]
theorem map_ker_dotProduct (χ : J → k) (γ : GL J k) : (kr χ).map γ.val.mulVecLin = kr (χ ᵥ* γ⁻¹.val) := by
  rw [map_eq_iff, comap_ker_dotProduct, vecMul_vecMul, γ.inv_mul, vecMul_one]
theorem ker_dotProduct_single (i : J) : kr (Pi.single i (1 : k)) = LinearMap.ker (LinearMap.proj i) := by ext; simp

theorem exists_axes {χ : J → J → k} (h : ⨅ i, kr (χ i) = ⊥) : ∃ γ : GL J k, ∀ i, χ i ᵥ* γ.val = Pi.single i 1 := by
  have : IsUnit (Matrix.of χ) := mulVec_injective_iff_isUnit.1 <| (injective_iff_map_eq_zero (Matrix.of χ).mulVecLin).2
    fun x e => h.le ((Submodule.mem_iInf _).2 (congrFun e))
  exact ⟨this.unit⁻¹, fun i => funext fun j => (congrFun₂ this.mul_val_inv i j).trans one_eq_pi_single⟩

variable [Nonempty J]

theorem Eqv.exact (h : Eqv 𝔠 ρ U f) (closed : ∀ t φ, Good 𝔠 (subs U t) φ → cob (f · φ) t = 0)
    (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1) (hU : Moves ρ U) (X : Set I) (stable : ∀ γ : Γ, ∀ i ∈ X, γ • i ∈ X)
    (all : ∀ χ, ∃ i ∈ X, U i = kr χ) (hX : ∀ t φ, Good 𝔠 (subs U t) φ → (∀ i ∈ t, i ∈ X) → f t φ = 0)
    (B : AddSubgroup A) (hB : ∀ γ : Γ, ∀ b ∈ B, γ • b ∈ B) (inj : Function.Injective fun a : A => 𝔠.c • a)
    (div : ∀ b ∈ B, ∃ a ∈ B, 𝔠.c • a = b) (mem : ∀ t φ, Good 𝔠 (subs U t) φ → f t φ ∈ B) :
    ∃ g, Eqv 𝔠 ρ U g ∧ (∀ t φ, g t φ ∈ B) ∧ ∀ t φ, Good 𝔠 (subs U t) φ → f t φ = cob (g · φ) t ∧ ((∀ i ∈ t, i ∈ X) → g t φ = 0) := by
  letI : SMul Γ B := ⟨fun γ b => ⟨_, hB γ _ b.2⟩⟩
  have sm (γ : Γ) (b : B) : B.subtype (γ • b) = γ • B.subtype b := rfl
  have i := B.subtype_injective
  letI := i.distribMulAction B.subtype sm
  have this (t φ) (a : Good 𝔠 (subs U t) φ) : ∃ b, B.subtype b = f t φ := ⟨⟨_, mem t φ a⟩, rfl⟩
  choose! f' e using this
  have h' : IsRelCochain 𝔠 ρ U X f' := ⟨fun t φ ψ a b => i (by rw [map_add, e _ _ a, e _ _ b, e _ _ (a.add b), h.add t φ ψ a b]),
    fun γ t φ a => i (by rw [sm, e _ _ a, e _ _ (hU.good a), h.smul γ t φ a]),
    fun t φ a b => i ((e t φ a).trans (b.elim (h.rel t φ a) (hX t φ a)))⟩
  obtain ⟨g, hg, H⟩ := h'.exact (fun t φ a => i (by
      rw [Z.K.map_cob]; exact (Z.K.cob_congr fun s l _ => e s φ (face a l)).trans (closed t φ a))) free hU stable
    ((dotProductEquiv k J).surjective.forall.2 fun χ _ => all χ)
    ⟨fun a b e => i (inj (congrArg Subtype.val e)), fun b => (div b b.2).elim fun a h => ⟨⟨a, h.1⟩, i h.2⟩⟩
  exact ⟨fun t φ => B.subtype (g t φ), ⟨fun t φ ψ a b => congrArg _ (hg.add t φ ψ a b), fun γ t φ a => congrArg _ (hg.smul γ t φ a),
    fun t φ a b => congrArg _ (hg.rel t φ a (.inl b))⟩, fun t φ => (g t φ).2,
    fun t φ a => ⟨by rw [← e t φ a, H t φ a, Z.K.map_cob], fun b => congrArg _ (hg.rel t φ a (.inr b))⟩⟩

theorem moves : Moves (.id (GL J k)) (FramedVertex.U (k := k) (J := J)) := fun _ _ => rfl

def Hyper (t : List (FramedVertex k J)) : Prop := ∀ v ∈ t, ∃ χ, v.U = kr χ

theorem Eqv.exact_framedVertex [DistribMulAction (GL J k) A] {f : List (FramedVertex k J) → ((J → k) → ℤ) → A} (h : Eqv 𝔠 (.id (GL J k)) FramedVertex.U f)
    (hA : Function.Bijective fun a : A => 𝔠.c • a) (closed : ∀ t φ, Good 𝔠 (subs FramedVertex.U t) φ → cob (f · φ) t = 0)
    (hX : ∀ t φ, Good 𝔠 (subs FramedVertex.U t) φ → Hyper t → f t φ = 0) :
    ∃ g, Eqv 𝔠 (.id (GL J k)) FramedVertex.U g ∧ ∀ t φ, Good 𝔠 (subs FramedVertex.U t) φ → f t φ = cob (g · φ) t ∧ (Hyper t → g t φ = 0) :=
  (h.exact closed (fun _ _ e => mul_eq_right.1 (congrArg FramedVertex.g e)) moves {v | ∃ χ, v.U = kr χ}
    (fun γ _ ⟨χ, e⟩ => ⟨_, (congrArg (Submodule.map _) e).trans (map_ker_dotProduct χ γ)⟩) (fun χ => ⟨⟨1, kr χ⟩, ⟨χ, rfl⟩, rfl⟩) hX ⊤
    (fun _ _ => id) hA.1 (fun b _ => (hA.2 b).imp fun _ => .intro trivial) fun _ _ _ => trivial).imp fun _ h => ⟨h.1, h.2.2⟩

variable (k J) in
abbrev axes : Set (Submodule k (J → k)) := Set.range fun i => LinearMap.ker (LinearMap.proj i : (J → k) →ₗ[k] k)

theorem good_prod {φ : J → k → ℤ} (h : ∀ i, Good 𝔠 (∅ : Set (Submodule k k)) (φ i)) : Good 𝔠 (axes k J) fun x => ∏ i, φ i (x i) :=
  (good_axes_iff _).2 ⟨1, fun _ => φ, fun _ => h, by simp⟩

theorem axes_ind {S : ((J → k) → ℤ) → Prop} (h : Good 𝔠 (axes k J) φ)
    (prod : ∀ φ : J → k → ℤ, (∀ i, Good 𝔠 (∅ : Set (Submodule k k)) (φ i)) → S fun x => ∏ i, φ i (x i))
    (add : ∀ φ ψ, Good 𝔠 (axes k J) φ → Good 𝔠 (axes k J) ψ → S φ → S ψ → S (φ + ψ)) : S φ := by
  obtain ⟨n, ψ, h, e⟩ := (good_axes_iff _).1 h
  rw [show φ = ∑ a, fun x => ∏ i, ψ a i (x i) by ext; simp [e]]
  exact (Finset.sum_induction _ (fun φ => Good 𝔠 (axes k J) φ ∧ S φ) (fun _ _ a b => ⟨a.1.add b.1, add _ _ a.1 b.1 a.2 b.2⟩)
    ⟨.zero, by simpa [Pi.zero_def] using prod 0 fun _ => .zero⟩ fun a _ => ⟨good_prod (h a), prod _ (h a)⟩).2

theorem Eqv.hyper [DistribMulAction (GL J k) A] {f : List (FramedVertex k J) → ((J → k) → ℤ) → A} (h : Eqv 𝔠 (.id (GL J k)) FramedVertex.U f)
    (deg : ∀ t φ, t.length ≠ Fintype.card J → f t φ = 0)
    (prod : ∀ (γ : J → GL J k) (φ : J → k → ℤ), (∀ i, Good 𝔠 (∅ : Set (Submodule k k)) (φ i)) →
      f (tup fun i => ⟨γ i, LinearMap.ker (LinearMap.proj i)⟩) (fun x => ∏ i, φ i (x i)) = 0)
    (t φ) (a : Good 𝔠 (subs FramedVertex.U t) φ) (b : Hyper t) : f t φ = 0 := by
  obtain l | ⟨u, rfl⟩ := length_ne_card_or_eq_tup J t
  · exact deg t φ l
  refine (eq_or_ne _ _).elim (fun e => ?_) (h.rel _ φ a)
  choose χ hχ using fun j => b _ (mem_tuple_iff.2 ⟨j, rfl⟩)
  simp only [subs_tup_eq_range, hχ] at e
  obtain ⟨γ, hγ⟩ := exists_axes e
  have : tup u = (tup fun i => (⟨γ⁻¹ * (u i).g, LinearMap.ker (LinearMap.proj i)⟩ : FramedVertex k J)).map (γ • ·) := by
    rw [map_tup_eq_tup_comp]
    exact congrArg _ (funext fun i => (FramedVertex.ext (mul_inv_cancel_left _ _) (map_eq_iff.2 (by rw [hχ, comap_ker_dotProduct, hγ, ker_dotProduct_single]))).symm)
  rw [this] at a ⊢
  have a' := moves.good a
  rw [subs_tup_eq_range] at a'
  rw [h.smul _ _ _ a, smul_eq_zero_iff_eq]
  exact axes_ind (S := (f _ · = 0)) a' (prod _) fun φ ψ a b c d => by rw [h.add, c, d, add_zero] <;> rwa [subs_tup_eq_range]

end ArtinSoluble.L.Op.Ker
