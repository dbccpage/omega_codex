import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.GroupRing
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Cusps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.FoxCocycles
open Matrix Function CompletedGroupRing Layers.Cusps

variable {G S M N k : Type} [Group G] [MulAction G S] [AddCommGroup M] [AddCommGroup N] [Field k]
  {g n : ℕ} {a b : Fin g → G} {c : Fin n → G}

abbrev generators (a b : Fin g → G) (c : Fin n → G) : (Fin g ⊕ Fin g) ⊕ Fin n → G :=
  Sum.elim (Sum.elim a b) c

def IsCocycle (f : G → S → M) : Prop := ∀ x y s, f (x * y) s = f x (y • s) + f y s

namespace IsCocycle
variable {f : G → S → M} (hf : IsCocycle f)
include hf

theorem apply_one : f 1 = 0 := funext fun s => by simpa using hf 1 1 s

theorem apply_inv (x : G) (s : S) : f x⁻¹ s = -f x (x⁻¹ • s) :=
  eq_neg_of_add_eq_zero_right (by rw [← hf, mul_inv_cancel, hf.apply_one, Pi.zero_apply])

theorem apply_prod (y : Fin n → G) (s : S) :
    f (List.ofFn y).prod s = ∑ j, f (y j) (((List.ofFn y).drop (j + 1)).prod • s) := by
  induction n with
  | zero => simp [hf.apply_one]
  | succ n ih => simp [hf _ _, ih, Fin.sum_univ_succ]

theorem map (φ : M →+ N) : IsCocycle fun x s => φ (f x s) := fun x y s => by simp [hf x y s]

end IsCocycle

variable (S M) in
@[ext] structure Wreath where
  val : S → M
  perm : Equiv.Perm S

namespace Wreath

instance instMul : Mul (Wreath S M) := ⟨fun x y => ⟨fun s => x.val (y.perm s) + y.val s, x.perm * y.perm⟩⟩
instance instOne : One (Wreath S M) := ⟨⟨0, 1⟩⟩
instance instInv : Inv (Wreath S M) := ⟨fun x => ⟨fun s => -x.val (x.perm.symm s), x.perm⁻¹⟩⟩

instance instGroup : Group (Wreath S M) :=
  .ofLeftAxioms (fun _ _ _ => Wreath.ext (funext fun _ => add_assoc _ _ _) rfl)
    (fun _ => Wreath.ext (funext fun _ => zero_add _) rfl) fun x => Wreath.ext
      (funext fun s => neg_add_eq_zero.2 (congrArg x.val (x.perm.symm_apply_apply s)))
      (inv_mul_cancel _)

instance instFinite [Finite S] [Finite M] : Finite (Wreath S M) :=
  .of_surjective (uncurry mk) fun x => ⟨(x.val, x.perm), rfl⟩

def permHom : Wreath S M →* Equiv.Perm S := .mk' perm fun _ _ => rfl

instance instMulAction : MulAction (Wreath S M) S := .compHom S permHom

def map (φ : M →+ N) : Wreath S M →* Wreath S N :=
  .mk' (fun x => ⟨φ ∘ x.val, x.perm⟩) fun _ _ => Wreath.ext (funext fun _ => map_add φ _ _) rfl

theorem map_injective {φ : M →+ N} (hφ : Injective φ) : Injective (map (S := S) φ) :=
  fun _ _ h => Wreath.ext (hφ.comp_left (congrArg val h)) (congrArg perm h :)

variable (a b c) in
def word (u : (Fin g ⊕ Fin g) ⊕ Fin n → S → M) : Wreath S M :=
  surfaceWord (fun i => ⟨u (.inl (.inl i)), MulAction.toPerm (a i)⟩)
    (fun i => ⟨u (.inl (.inr i)), MulAction.toPerm (b i)⟩)
    fun i => ⟨u (.inr i), MulAction.toPerm (c i)⟩

theorem map_word (φ : M →+ N) (u : (Fin g ⊕ Fin g) ⊕ Fin n → S → M) :
    map φ (word a b c u) = word a b c fun i s => φ (u i s) := map_surfaceWord _

end Wreath

theorem map_foxDerivative {A B : Type} [Ring A] [Ring B] (φ : A →+* B) (r : G →* A) (i) :
    φ (foxDerivative r a b c i) = foxDerivative ((φ : A →* B).comp r) a b c i := by
  rcases i with (i | i) | i <;> simp [foxDerivative]

theorem foxDerivative_comp {H A : Type} [Group H] [Ring A] (r : H →* A) (φ : G →* H) :
    foxDerivative (r.comp φ) a b c = foxDerivative r (φ ∘ a) (φ ∘ b) (φ ∘ c) := by
  simp [foxDerivative, map_list_prod φ, comp_def]

variable (G) in
def stabilizer (w : S → k) : Subgroup G where
  carrier := {x | ∀ s, w (x • s) = w s}
  one_mem' := by simp
  mul_mem' hx hy s := by rw [mul_smul, hx, hy]
  inv_mem' {x} hx s := by rw [← hx, smul_inv_smul]

theorem prod_drop_mem {H : Subgroup G} {y : Fin n → G}
    (h : ∀ j : Fin n, ((List.ofFn y).drop (j + 1)).prod ∈ H → y j ∈ H) (m : ℕ) :
    ((List.ofFn y).drop m).prod ∈ H := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ] at h ⊢
    have ih := ih fun j => h j.succ
    cases m with
    | zero => exact mul_mem (h 0 (ih 0)) (ih 0)
    | succ m => exact ih m

section foxMap
variable [Fintype S] [DecidableEq S]

theorem vecMul_permutationMatrix (v : S → k) (x : G) :
    v ᵥ* permutationMatrix G S k x = fun s => v (x • s) := by
  ext s
  simp [vecMul, dotProduct, permutationMatrix]

theorem permutationMatrix_mulVec (w : S → k) (x : G) :
    permutationMatrix G S k x *ᵥ w = fun s => w (x⁻¹ • s) := by
  ext s
  simp [mulVec, dotProduct, permutationMatrix, smul_eq_iff_eq_inv_smul x]

variable (S k) in
def foxMap (a b : Fin g → G) (c : Fin n → G) : ((Fin g ⊕ Fin g) ⊕ Fin n → S → k) →ₗ[k] S → k :=
  ∑ i, (foxDerivative (permutationMatrix G S k) a b c i).vecMulLinear ∘ₗ LinearMap.proj i

theorem foxMap_apply (u : (Fin g ⊕ Fin g) ⊕ Fin n → S → k) :
    foxMap S k a b c u = ∑ i, u i ᵥ* foxDerivative (permutationMatrix G S k) a b c i :=
  LinearMap.sum_apply ..

theorem foxMap_single (i : (Fin g ⊕ Fin g) ⊕ Fin n) (v : S → k) :
    foxMap S k a b c (Pi.single i v) = v ᵥ* foxDerivative (permutationMatrix G S k) a b c i := by
  rw [foxMap_apply, Fintype.sum_eq_single i fun j hj => by simp [hj], Pi.single_eq_same]

theorem IsCocycle.apply_surfaceWord {f : G → S → k} (hf : IsCocycle f) :
    f (surfaceWord a b c) = foxMap S k a b c (f ∘ generators a b c) := by
  ext s
  rw [surfaceWord, hf, hf.apply_prod, hf.apply_prod, foxMap_apply, Finset.sum_apply,
    Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp only [foxDerivative, generators, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    ← vecMul_vecMul, vecMul_sub, vecMul_one, vecMul_permutationMatrix, Pi.sub_apply, hf _ _,
    hf.apply_inv, mul_smul, add_left_inj]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem IsCocycle.foxMap_eq_zero {f : G → S → k} (hf : IsCocycle f) (h : surfaceWord a b c = 1) :
    foxMap S k a b c (f ∘ generators a b c) = 0 := by
  rw [← hf.apply_surfaceWord, h, hf.apply_one]

theorem Wreath.word_eq_one (h : surfaceWord a b c = 1) {u : (Fin g ⊕ Fin g) ⊕ Fin n → S → k}
    (hu : foxMap S k a b c u = 0) : word a b c u = 1 := by
  refine Wreath.ext ((IsCocycle.apply_surfaceWord fun _ _ _ => rfl).trans (.trans ?_ hu))
    ((map_surfaceWord permHom).trans ((map_surfaceWord (a := a) (b := b) (c := c)
      (MulAction.toPermHom G S)).symm.trans (by rw [h, map_one]; rfl)))
  rw [foxMap_apply, foxMap_apply,
    show permutationMatrix (Wreath S k) S k = (permutationMatrix _ S k).comp permHom from rfl,
    show permutationMatrix G S k = (permutationMatrix _ S k).comp (MulAction.toPermHom G S) from rfl,
    foxDerivative_comp, foxDerivative_comp]
  exact Finset.sum_congr rfl fun i _ => by rcases i with (i | i) | i <;> rfl

theorem foxMap_dotProduct (u : (Fin g ⊕ Fin g) ⊕ Fin n → S → k) {w : S → k}
    (hw : ∀ (x : G) s, w (x • s) = w s) : foxMap S k a b c u ⬝ᵥ w = ∑ i, u (.inr i) ⬝ᵥ w := by
  rw [foxMap_apply, sum_dotProduct]
  simp [← dotProduct_mulVec, foxDerivative, ← mulVec_mulVec, sub_mulVec, permutationMatrix_mulVec, hw]

theorem foxMap_surjective (hn : n ≠ 0) : Surjective (foxMap S k a b c) := fun v => by
  obtain ⟨w, rfl⟩ := vecMul_surjective_iff_isUnit.2
    ((Group.isUnit ((List.ofFn c).drop 1).prod).map (permutationMatrix G S k)) v
  exact ⟨_, foxMap_single (.inr ⟨0, Nat.pos_of_ne_zero hn⟩) w⟩

theorem generators_mem_stabilizer {w : S → k}
    (hab : ∀ j, foxDerivative (permutationMatrix G S k) a b c (.inl j) *ᵥ w = 0)
    (hc : ∀ i, ((permutationMatrix G S k (c i) - 1) *
      foxDerivative (permutationMatrix G S k) a b c (.inr i)) *ᵥ w = 0) (i) :
    generators a b c i ∈ stabilizer G w := by
  have conj {x y t : G} (h : ((permutationMatrix G S k x - 1) * permutationMatrix G S k (y * t)) *ᵥ w
      = 0) (ht : t ∈ stabilizer G w) : y⁻¹ * x * y ∈ stabilizer G w := fun s => by
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, permutationMatrix_mulVec, sub_eq_zero] at h
    simpa [mul_smul, inv_mem ht _] using (congrFun h (x • y • s)).symm
  have cusp (i : Fin n) (ht : ((List.ofFn c).drop (i + 1)).prod ∈ stabilizer G w) :
      c i ∈ stabilizer G w := by
    simpa using conj (x := c i) (y := 1) (by rw [one_mul]; exact hc i) ht
  have handle (j : Fin g) (ht : ((List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).drop (j + 1)).prod
      ∈ stabilizer G w) : a j ∈ stabilizer G w ∧ b j ∈ stabilizer G w := by
    have h₁ := conj (hab (.inl j)) (mul_mem ht (prod_drop_mem cusp 0))
    have h₂ := conj (hab (.inr j)) (mul_mem ht (prod_drop_mem cusp 0))
    have hb : b j ∈ stabilizer G w := by simpa [mul_assoc] using mul_mem (mul_mem h₂ h₁) (inv_mem h₂)
    exact ⟨by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hb) h₂) hb, hb⟩
  have tail := prod_drop_mem (y := fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹) fun j ht =>
    (handle j ht).elim fun ha hb => mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  rcases i with (j | j) | i
  exacts [(handle j (tail _)).1, (handle j (tail _)).2, cusp i (prod_drop_mem cusp _)]

end foxMap

variable [TopologicalSpace G] {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_continuous_padicInt {T : Type} [TopologicalSpace T] (f : ∀ m, T → ZMod (ℓ ^ m))
    (hc : ∀ m, Continuous (f m))
    (h : ∀ m m' (h : m ≤ m') x, ZMod.castHom (pow_dvd_pow ℓ h) _ (f m' x) = f m x) :
    ∃ F : T → ℤ_[ℓ], Continuous F ∧ ∀ m x, PadicInt.toZModPow m (F x) = f m x := by
  have (x : T) : ∃ z : ℤ_[ℓ], ∀ m, PadicInt.toZModPow m z = f m x := by
    refine ⟨PadicInt.lift (f := fun m => Polynomial.eval₂RingHom (Int.castRingHom _) (f m x))
      (fun m m' hm => Polynomial.ringHom_ext' (Subsingleton.elim _ _) (by simpa using h m m' hm x))
      .X, fun m => ?_⟩
    rw [← RingHom.comp_apply, PadicInt.lift_spec]
    exact Polynomial.eval₂_X _ _
  choose F hF using this
  refine ⟨F, Metric.continuous_iff'.2 fun x δ hδ => ?_, fun m x => hF x m⟩
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt ℓ hδ
  filter_upwards [((IsLocallyConstant.iff_continuous _).2 (hc m)).eventually_eq x] with y hy
  refine lt_of_le_of_lt ?_ hm
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.sub_mem_ker_iff, hF, hF, hy]

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem mem_of_generators (h : IsSurfacePresentation a b c) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (hg : ∀ i, generators a b c i ∈ H) (x : G) : x ∈ H :=
  H.topologicalClosure_minimal le_rfl hH <| (topologicalClosure_eq_top h
    (fun i => hg (.inl (.inl i))) (fun i => hg (.inl (.inr i))) fun i => hg (.inr i)).ge trivial

theorem IsCocycle.ext [TopologicalSpace M] [T2Space M] {f f' : G → S → M} (hf : IsCocycle f)
    (hf' : IsCocycle f') (h : IsSurfacePresentation a b c) (hc : Continuous f) (hc' : Continuous f')
    (he : f ∘ generators a b c = f' ∘ generators a b c) : f = f' :=
  funext <| mem_of_generators h
    { carrier := {x | f x = f' x}
      one_mem' := hf.apply_one.trans hf'.apply_one.symm
      mul_mem' := fun hx hy => funext fun s => by rw [hf, hf', hx, hy]
      inv_mem' := fun hx => funext fun s => by rw [hf.apply_inv, hf'.apply_inv, hx] }
    (isClosed_eq hc hc') (congrFun he)

variable [TopologicalSpace S] [DiscreteTopology S] [ContinuousSMul G S]

theorem exists_cocycle_of_finite [Finite S] [Finite M] [TopologicalSpace M]
    (h : IsSurfacePresentation a b c) {u : (Fin g ⊕ Fin g) ⊕ Fin n → S → M}
    (hu : Wreath.word a b c u = 1) :
    ∃ f : G → S → M, Continuous f ∧ IsCocycle f ∧ f ∘ generators a b c = u := by
  obtain ⟨φ, ⟨hφ, ha, hb, hc⟩, -⟩ := h.2 _ _ _ _ hu
  have hg : ∀ i, φ (generators a b c i) = ⟨u i, MulAction.toPerm (generators a b c i)⟩ :=
    Sum.rec (Sum.rec (congrFun ha) (congrFun hb)) (congrFun hc)
  have hp : ∀ x, (φ x).perm = MulAction.toPerm x := by
    refine mem_of_generators h ((Wreath.permHom.comp φ).eqLocus (MulAction.toPermHom G S)) ?_
      fun i => congrArg Wreath.perm (hg i)
    convert isClosed_eq (g := fun (x : G) (s : S) => x • s) (hφ.comp fun y => ⇑y.perm).continuous
      (by fun_prop)
    exact Set.ext fun _ => DFunLike.ext'_iff
  refine ⟨fun x => (φ x).val, (hφ.comp Wreath.val).continuous, fun x y s => ?_,
    funext fun i => congrArg Wreath.val (hg i)⟩
  simp only [map_mul, ← MulAction.toPerm_apply y, ← hp]
  rfl

theorem exists_cocycle_padicInt [Finite S] (h : IsSurfacePresentation a b c)
    {u : (Fin g ⊕ Fin g) ⊕ Fin n → S → ℤ_[ℓ]} (hu : Wreath.word a b c u = 1) :
    ∃ f : G → S → ℤ_[ℓ], Continuous f ∧ IsCocycle f ∧ f ∘ generators a b c = u := by
  choose f hc hf hg using fun m => exists_cocycle_of_finite h
    ((Wreath.map_word (PadicInt.toZModPow m).toAddMonoidHom u).symm.trans (by rw [hu, map_one]))
  have hg m i s : f m (generators a b c i) s = PadicInt.toZModPow m (u i s) := congrFun₂ (hg m) i s
  have compat m m' (hm : m ≤ m') :
      (fun x s => ZMod.castHom (pow_dvd_pow ℓ hm) (ZMod (ℓ ^ m)) (f m' x s)) = f m :=
    ((hf m').map (ZMod.castHom (pow_dvd_pow ℓ hm) (ZMod (ℓ ^ m))).toAddMonoidHom).ext (hf m) h
      (by fun_prop) (hc m) (funext₂ fun i s => by simp [hg, hm])
  choose F hF e using fun s => exists_continuous_padicInt (fun m x => f m x s) (by fun_prop)
    fun m m' hm x => congrFun₂ (compat m m' hm) x s
  refine ⟨fun x s => F s x, continuous_pi hF, fun x y s => ?_, funext₂ fun i s => ?_⟩ <;>
    exact PadicInt.ext_of_toZModPow.1 fun m => by simp [e, hg, hf m _ _]

variable [Fintype S] [DecidableEq S]

theorem exists_cocycle (h : IsSurfacePresentation a b c) {u : (Fin g ⊕ Fin g) ⊕ Fin n → S → ℚ_[ℓ]}
    (hu : foxMap S ℚ_[ℓ] a b c u = 0) :
    ∃ f : G → S → ℚ_[ℓ], Continuous f ∧ IsCocycle f ∧ f ∘ generators a b c = u := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[ℓ]) (uncurry u)
  choose v hv using hd
  have hd : (d.1 : ℚ_[ℓ]) ≠ 0 := by simp
  let φ : ℤ_[ℓ] →+ ℚ_[ℓ] := .mk' (fun z => (d.1 : ℚ_[ℓ])⁻¹ * z) fun _ _ => mul_add _ _ _
  have hφ : Injective φ := (mul_right_injective₀ (inv_ne_zero hd)).comp Subtype.val_injective
  have e : (fun i s => φ (curry v i s)) = u :=
    funext₂ fun i s => (inv_mul_eq_iff_eq_mul₀ hd).2 (hv (i, s))
  obtain ⟨f, hc, hf, hg⟩ := exists_cocycle_padicInt h (u := curry v)
    (Wreath.map_injective hφ (by rw [Wreath.map_word, e, Wreath.word_eq_one h.1 hu, map_one]))
  have : Continuous φ := continuous_const.mul continuous_subtype_val
  exact ⟨_, by fun_prop, hf.map φ, by rw [← e, ← hg]; rfl⟩

theorem exists_foxMap_eq (h : IsSurfacePresentation a b c) {v : S → k}
    (hv : ∀ w : S → k, (∀ (x : G) s, w (x • s) = w s) → v ⬝ᵥ w = 0) :
    ∃ u, foxMap S k a b c u = v ∧ ∀ i, ∃ w : S → k, ∀ s, u (.inr i) s = w (c i • s) - w s := by
  let C : (Fin g ⊕ Fin g) ⊕ Fin n → Matrix S S k :=
    Sum.elim 1 fun i => permutationMatrix G S k (c i) - 1
  suffices v ∈ LinearMap.range (foxMap S k a b c ∘ₗ .piMap fun i => (C i).vecMulLinear) by
    obtain ⟨u, hu⟩ := this
    exact ⟨_, hu, fun i => ⟨u (.inr i), by simp [C, vecMul_permutationMatrix]⟩⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ v).1 fun φ hφ => ?_
  obtain ⟨w, rfl⟩ := (dotProductEquiv k S).surjective φ
  have hw i : (C i * foxDerivative (permutationMatrix G S k) a b c i) *ᵥ w = 0 := by
    refine dotProduct_eq_zero _ fun y => ?_
    rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm, ← vecMul_vecMul, ← foxMap_single]
    exact (Submodule.mem_dualAnnihilator _).1 hφ _ ⟨Pi.single i y, congrArg (foxMap S k a b c)
      (funext (Pi.apply_single (fun i y => y ᵥ* C i) (fun _ => zero_vecMul _) i y))⟩
  refine (dotProduct_comm w v).trans (hv w (mem_of_generators h (stabilizer G w) ?_
    (generators_mem_stabilizer (fun j => by simpa [C] using hw (.inl j)) fun i => hw (.inr i))))
  exact (isClosed_discrete {σ : S → S | ∀ s, w (σ s) = w s}).preimage
    (f := fun (x : G) (s : S) => x • s) (by fun_prop)

theorem exists_cocycle_of_cusps (h : IsSurfacePresentation a b c) {t : Fin n → S → ℚ_[ℓ]}
    (ht : ∀ w : S → ℚ_[ℓ], (∀ (x : G) s, w (x • s) = w s) → ∑ i, t i ⬝ᵥ w = 0) :
    ∃ f : G → S → ℚ_[ℓ], Continuous f ∧ IsCocycle f ∧
      ∀ i, ∃ w : S → ℚ_[ℓ], ∀ s, f (c i) s = t i s + (w (c i • s) - w s) := by
  obtain ⟨u, hu, hw⟩ := exists_foxMap_eq h (v := -foxMap S ℚ_[ℓ] a b c (Sum.elim 0 t)) fun w hw => by
    simpa [foxMap_dotProduct _ hw] using ht w hw
  obtain ⟨f, hc, hf, hg⟩ := exists_cocycle h ((map_add _ _ u).trans (add_eq_zero_iff_eq_neg'.2 hu))
  refine ⟨f, hc, hf, fun i => ?_⟩
  obtain ⟨w, hw⟩ := hw i
  exact ⟨w, fun s => (congrFun₂ hg (.inr i) s).trans (congrArg (t i s + ·) (hw s))⟩

theorem isCompl_range_foxMap [CharZero k] (h : IsSurfacePresentation a b c) (hn : n = 0)
    {I : Submodule k (S → k)} (hI : ∀ w, w ∈ I ↔ ∀ (x : G) s, w (x • s) = w s) :
    IsCompl I (LinearMap.range (foxMap S k a b c)) := by
  classical
  subst hn
  let B : LinearMap.BilinForm k (S → k) := (dotProductBilin k k).flip
  have : LinearMap.range (foxMap S k a b c) = B.orthogonal I := by
    refine le_antisymm ?_ fun v hv =>
      (exists_foxMap_eq h fun w hw => hv w ((hI w).2 hw)).imp fun _ hu => hu.1
    rintro _ ⟨u, rfl⟩ w hw
    exact foxMap_dotProduct u ((hI w).1 hw)
  rw [this, LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint
    fun v w e => (dotProduct_comm v w).trans e, Submodule.disjoint_def]
  refine fun v hv ho => funext fun s => ?_
  have : v ⬝ᵥ (fun t => if v t = v s then 1 else 0) = 0 := ho _ ((hI _).2 (by simp [(hI v).1 hv]))
  have : ∑ t with v t = v s, v s = 0 := by
    rw [← this, Finset.sum_filter]
    exact Finset.sum_congr rfl fun t _ => by by_cases e : v t = v s <;> simp [e]
  rw [Finset.sum_const, smul_eq_zero] at this
  exact this.resolve_left (Finset.card_ne_zero.2 ⟨s, by simp⟩)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.FoxCocycles
