import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctors.FunctorsWithLetters
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.ChainFunctors
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Resolution
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace PatchedFunctors
open CategoryTheory Ch _root_.ArtinAllFields.Cx Sh Function
variable {p : ℕ} {ι R R' : Type} [CommRing R] [CommRing R'] [Algebra R R']

section
variable {M N P M' N' P' : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]
  [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup P'] [Module R M'] [Module R N'] [Module R P'] {f : M →ₗ[R] N} {g : N →ₗ[R] P} {f' : M' →ₗ[R] N'} {g' : N' →ₗ[R] P'}

variable (R') in
theorem Quo.bc (h : Quo p f) : Quo p (f.baseChange R') := by
  have := lTensor_exact R' (f := p • LinearMap.id) h.2 h.1
  rw [← Nat.cast_smul_eq_nsmul R, LinearMap.lTensor_smul, LinearMap.lTensor_id, Nat.cast_smul_eq_nsmul] at this
  exact ⟨f.lTensor_surjective R' h.1, this⟩

theorem Quo.sum (h : Quo p f) (a : M' ≃ₗ[R] ι →₀ M) (b : N' ≃ₗ[R] ι →₀ N) (e : ∀ v i, b (f' v) i = f (a v i)) : Quo p f' := by
  refine ⟨fun y => ?_, fun y => ⟨fun z => ?_, ?_⟩⟩
  · obtain ⟨v, k⟩ := Finsupp.mapRange_surjective f f.map_zero h.1 (b y)
    exact ⟨a.symm v, b.injective (by ext; simp [e, ← k])⟩
  · obtain ⟨v, k⟩ := (Set.ext_iff.1 (Finsupp.range_mapRange (fun v : M => p • v) (smul_zero _)) (a y)).2 fun i => (h.2 _).1 (by simp [← e, z])
    exact ⟨a.symm v, a.injective (by ext; simp [← k])⟩
  · rintro ⟨v, rfl⟩
    exact b.injective (by ext i; simpa [e] using h.2.apply_apply_eq_zero (a v i))

variable (p R N) in
def ModFree : Prop := ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M) (_ : Module.Free R M) (f : M →ₗ[R] N), Quo p f

theorem ModFree.sum (h : ModFree p R N) (b : N' ≃ₗ[R] ι →₀ N) : ModFree p R N' := let ⟨M, _, _, _, f, h⟩ := h
  ⟨ι →₀ M, _, _, inferInstance, b.symm ∘ₗ Finsupp.mapRange.linearMap f, h.sum (.refl ..) b (by simp)⟩

theorem ModFree.sec (h : ModFree p R N) (k : ModFree p R P) (su : Surjective g) : ∃ s, g ∘ₗ s = .id := by
  obtain ⟨M, _, _, _, f, k⟩ := k
  obtain ⟨_, _, _, _, a, h⟩ := h
  obtain ⟨s, e⟩ := Module.projective_lifting_property g f su
  refine ⟨(LinearMap.ker f).liftQ s (fun v z => ?_) ∘ₗ (f.quotKerEquivOfSurjective k.1).symm, LinearMap.ext (k.1.forall.2 fun v => by simpa using congr($e v))⟩
  obtain ⟨v, rfl⟩ := (k.2 v).1 z
  obtain ⟨w, e⟩ := h.1 (s v)
  simpa [e] using h.2.apply_apply_eq_zero w

variable (f g) in
def Spl : Prop := g ∘ₗ f = 0 ∧ ∃ r s, r ∘ₗ f = .id ∧ g ∘ₗ s = .id ∧ f ∘ₗ r + s ∘ₗ g = .id

theorem Spl.of (i : Injective f) (e : Exact f g) (s : ∃ s, g ∘ₗ s = .id) : Spl f g := by
  obtain ⟨s, h⟩ := s
  obtain ⟨a, rfl, rfl⟩ := e.splitSurjectiveEquiv i ⟨s, h⟩
  refine ⟨?_, .fst .. ∘ₗ a.1, a.symm.1 ∘ₗ .inr .., ?_, ?_, ?_⟩ <;> ext <;> simp [← map_add]

theorem Spl.bc (h : Spl f g) : Spl (f.baseChange R') (g.baseChange R') := by
  obtain ⟨z, r, s, h⟩ := h
  refine ⟨?_, r.baseChange R', s.baseChange R', ?_⟩ <;> simp [← LinearMap.baseChange_comp, ← LinearMap.baseChange_add, z, h]

theorem Spl.sum (h : Spl f g) (a : M' ≃ₗ[R] ι →₀ M) (b : N' ≃ₗ[R] ι →₀ N) (c : P' ≃ₗ[R] ι →₀ P) (e : ∀ v i, b (f' v) i = f (a v i)) (e' : ∀ v i, c (g' v) i = g (b v i)) : Spl f' g' := by
  obtain ⟨z, r, s, h⟩ := h
  simp [LinearMap.ext_iff] at z h
  refine ⟨LinearMap.ext fun _ => c.injective ?_, a.symm.1 ∘ₗ Finsupp.mapRange.linearMap r ∘ₗ b.1, b.symm.1 ∘ₗ Finsupp.mapRange.linearMap s ∘ₗ c.1,
    LinearMap.ext fun _ => a.injective ?_, LinearMap.ext fun _ => c.injective ?_, LinearMap.ext fun _ => b.injective ?_⟩ <;> ext <;> simp [e, e', z, h]

theorem isSplit_of {X Y Z : CyclicPatchedModules.Cx R} {f : X ⟶ Y} {g : Y ⟶ Z} (h : ∀ i, Spl (f.f i).hom (g.f i).hom) : CyclicPatchedModules.IsSplit f g :=
  ⟨HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (h i).1, fun i => let ⟨r, s, a, b, c⟩ := (h i).2
    ⟨ModuleCat.ofHom r, ModuleCat.ofHom s, ModuleCat.hom_ext a, ModuleCat.hom_ext b, ModuleCat.hom_ext c⟩⟩
end

variable [Fact p.Prime] {n N M : ℕ} {K H : Type} [Group H] [Field K] [NumberField K] (X : Side p K) {S : Set (Pl K)}

theorem res_surjective (𝔅 : Set (GA K N × H × R)) {A A' : Set (Pos K)} (le : A' ⊆ A) (V k) : Surjective ((chMap X S 𝔅 (𝟙 V) le).f k).hom := fun v => by
  obtain ⟨w, m, e⟩ := Sys.mem_of_deg (Φ := sysOf X S 𝔅 V A') (AddMonoidHom.id (sysOf X S 𝔅 V A').Ch) (S := (DifferentialGrading.X (-k)).map ((sysOf X S 𝔅 V A).map (sysOf X S 𝔅 V A') id id).toAddMonoidHom)
    (fun s a m l => ⟨Sys.of _ s a, Sys.of_mem l, ((isMap_sysOf X S 𝔅 (𝟙 V) le).map_of m).trans (by rw [List.map_id]; rfl)⟩) v.2
  exact ⟨⟨w, m⟩, IsDifferentialGraded.val_injective _ ((IsDifferentialGraded.val_toHom _ _ (isHom_sysOf X S 𝔅 _ le) _).trans e)⟩

variable [Algebra ℤ_[p] R']

variable (S) in
theorem exists_infl (δ : Fin N → (Af K)ˣ →* R'ˣ) (B : Blk N M K) (j : Fin n → Fin N) : ∃ e : ∀ A, infl n ⋙ chains X S (torRel X S δ B j) A ≅ chains X S (parRel X S δ B) A,
    (∀ A (T : Oper N R' X S), Functor.whiskerLeft _ (T.nat _ A) ≫ (e A).hom = (e A).hom ≫ T.nat _ A) ∧
    ∀ A A' le, Functor.whiskerLeft _ (chainsRestrict X S _ le) ≫ (e A').hom = (e A).hom ≫ chainsRestrict X S _ le := by
  have im : parRel X S δ B = (fun b => (b.1, b.2.1.1, b.2.2)) '' torRel X S δ B j :=
    Set.ext fun b => ⟨fun h => let ⟨t, k, _⟩ := h; ⟨(b.1, (b.2.1, t ∘ j), b.2.2), ⟨h, t, k, rfl⟩, rfl⟩, by rintro ⟨_, h, rfl⟩; exact h.1⟩
  have eq (V : Rep.{0} R' (GA K M)) : indSub (torRel X S δ B j) ((infl n).obj V) = indSub (parRel X S δ B) V := by
    conv_rhs => rw [im]; simp only [indSub, Set.forall_mem_image]
    rfl
  have sq {V V' : Rep.{0} R' (GA K M)} {a a' : Submodule R' (GA K N → V)} {b b' : Submodule R' (GA K N → V')} (h : a = a') (k : b = b') (A A' f) :
      (IsDifferentialGraded.toHom _ _ (Sys.map _ _ id f) : functionChainComplex X S a A ⟶ functionChainComplex X S b A') ≫ eqToHom (congrArg (functionChainComplex X S · A') k) =
      eqToHom (congrArg (functionChainComplex X S · A) h) ≫ (IsDifferentialGraded.toHom _ _ (Sys.map _ _ id f) : functionChainComplex X S a' A ⟶ functionChainComplex X S b' A') := by subst h k; simp
  have op {V : Rep.{0} R' (GA K M)} {a b : Submodule R' (GA K N → V)} (h : a = b) (A) (T : Oper N R' X S) :
      T.on a A ≫ eqToHom (congrArg (functionChainComplex X S · A) h) = eqToHom (congrArg (functionChainComplex X S · A) h) ≫ T.on b A := by subst h; simp
  exact ⟨fun A => NatIso.ofComponents (fun V => eqToIso (congrArg (functionChainComplex (W := V) X S · A) (eq V))) fun {V V'} f => sq (eq V) (eq V') A A _,
    fun A T => NatTrans.ext (funext fun V => op (eq V) A T), fun A A' _ => NatTrans.ext (funext fun V => sq (eq V) (eq V) A A' _)⟩

variable (B : Blk n M K) (δ : Fin (n + 1) → (Af K)ˣ →* R'ˣ) (lev : IsLev p S)

include lev in
theorem op_proj (T : Oper (n + 1) R' X S) (V) : (T.nat _ _).app V ≫ (highChainRestriction X S B δ).app V = (highChainRestriction X S B δ).app V ≫ (T.nat _ _).app V :=
  (T.chMap_on _ (𝟙 V) (allow_le X S (Set.subset_univ _)) (X.isSupp_allow lev) (X.isSupp_allow lev)).symm

def endOp (T : Oper (n + 1) R' X S) : highChainRestrictionKernel X S B δ ⟶ highChainRestrictionKernel X S B δ := ⟨fun V => kerMap _ (op_proj X B δ lev T V), fun _ _ f =>
  HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext congr(($((T.nat _ _ : highChainFunctor X S B δ .univ ⟶ _).naturality f).f i).hom v.1))⟩

variable (R) (T : ι → Oper (n + 1) R' X S) (T' : ι → Oper n R' X S)

def pre : Pre ι R' (Rep.{0} R (GroupTimesTorus n M K)) where
  E := ⟨baseChangeRep R' ⋙ lowChainFunctor X S B (Fin.init δ), fun ν => Functor.whiskerLeft _ ((T' ν).nat _ _), fun _ i h => @ModuleCat.isZero_of_subsingleton _ _ _ (ExactFreeChains.nonpos X _ i h)⟩
  B := ⟨baseChangeRep R' ⋙ highChainRestrictionKernel X S B δ, fun ν => Functor.whiskerLeft _ (endOp X B δ lev (T ν)), fun _ i h => @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun _ _ => Subtype.ext ((ExactFreeChains.nonpos X _ i h).elim _ _)⟩⟩
  W := ⟨baseChangeRep R' ⋙ highChainFunctor X S B δ .univ, fun ν => Functor.whiskerLeft _ ((T ν).nat _ _), fun _ i h => @ModuleCat.isZero_of_subsingleton _ _ _ (ExactFreeChains.nonpos X _ i h)⟩
  X := ⟨baseChangeRep R' ⋙ highChainFunctor X S B δ {true}, fun ν => Functor.whiskerLeft _ ((T ν).nat _ _), fun _ i h => @ModuleCat.isZero_of_subsingleton _ _ _ (ExactFreeChains.nonpos X _ i h)⟩
  incl := Functor.whiskerLeft _ (kerι _)
  proj := Functor.whiskerLeft _ (highChainRestriction X S B δ)
  op_incl _ := rfl
  op_proj ν := NatTrans.ext (funext fun _ => op_proj X B δ lev (T ν) _)

theorem exists_res (pos : n ≠ 0) (w : B.V ⊆ wild p K) {J J₀ : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt B.V J) (h₀ : IsCompactOpenSubgroupAt B.V J₀) : ∃ 𝔫 : NeatLevel p B,
    ∀ {ι R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] [Algebra ℤ_[p] R'] [IsSt p R] [IsSt p R'] {S} {δ : _ → _ →* R'ˣ} (h : IsChar p S δ) (T : ι → _) T' (π : ℤ → _),
      (∀ k, ∃ W : Rep.{0} R J, IsSmoothRep W ∧ Module.Free R W ∧ (∀ g : J, g.1 ∈ J₀ → ∀ w, ∃ y, W.ρ g w = w + p • y) ∧ Nonempty (π k ≅ (compactInductionFunctor _ B.V J).obj W)) →
      (pre R X B δ h.lev T T').Res p (Module.Free R' ·) {V | 𝔫.IsBasic S V} fun k => (infl n).obj (π k) := by
  refine (exists_neat_level_resolution w hJ h₀).imp fun 𝔫 ex ι R R' _ _ _ _ _ _ S δ h T T' π test => ?_
  obtain ⟨𝒬, res, top⟩ := ex R S h.lev
  obtain ⟨s₁, s₂, s₃⟩ := isSum X (w.trans h.lev.2) h pos
  let Y := pre R X B δ h.lev T T'
  have all (P : (Rep.{0} R (GroupTimesTorus n M K) ⥤ CyclicPatchedModules.Cx R') → Prop) (k : ∀ Φ, IsSum S B Φ → P (baseChangeRep R' ⋙ Φ)) : Y.All fun Z => P Z.Φ := ⟨k _ s₁, k _ s₂, k _ (s₃ _), k _ (s₃ _)⟩
  have split {V : Rep.{0} R' _} (lv : IsSmoothOfLevel S B V) (fr : Module.Free R' V ∨ ModFree p R' V) : CyclicPatchedModules.IsSplit ((kerι (highChainRestriction X S B δ)).app V) ((highChainRestriction X S B δ).app V) := by
    refine isSplit_of fun k => .of Subtype.val_injective (LinearMap.exact_subtype_ker_map _) ?_
    have su : Surjective (((highChainRestriction X S B δ).app V).f k).hom := res_surjective X _ (allow_le X S (Set.subset_univ _)) V k
    obtain ⟨_, a, -⟩ := s₃ .univ k
    obtain ⟨_, b, -⟩ := s₃ {true} k
    rcases fr with fr | fr
    · have := Module.Free.of_equiv (b V lv).symm
      exact Module.projective_lifting_property _ _ su
    · exact (fr.sum (a V lv)).sec (fr.sum (b V lv)) su
  have red {V V'} (lv : IsSmoothOfLevel S B V) (m : V' ∈ 𝒬) (q : ModP p V V') : Y.Red p (Module.Free R' ·) V V' := by
    obtain ⟨_, f, q⟩ := q
    have fr : Module.Free R' ((baseChangeRep R').obj V) := inferInstanceAs (Module.Free R' (TensorProduct R R' V))
    refine ⟨split lv.bc (.inl fr), f, all (fun Φ => ∀ i, Module.Free R' ((Φ.obj V).X i) ∧ Quo p ((Φ.map f).f i).hom) fun Φ s k => ?_⟩
    obtain ⟨_, e, nat⟩ := s k
    exact ⟨.of_equiv (e _ lv.bc).symm, (Quo.bc (f := f.hom.toLinearMap) R' q).sum (e _ lv.bc) (e _ (res _ m).1.bc) (nat _ _ _ _ ((baseChangeRep R').map f))⟩
  refine ⟨𝒬, fun k => ?_, fun V m => ?_⟩
  · obtain ⟨W, a, b, c, ⟨e⟩⟩ := test k
    obtain ⟨lv, V, m, q⟩ := top W _ a b c e
    exact ⟨V, m, red lv m q⟩
  obtain ⟨lv, ⟨_, ⟨e⟩⟩, V₂, m₂, V₁, m₁, a, b, s, i, ex, l, V₀, m₀, lv₀, q⟩ := res V m
  obtain ⟨F, _, _, _, f, fr⟩ : ModFree p R V := .sum ⟨R, _, _, inferInstance, (Ideal.span {(p : R)}).mkQ, Submodule.mkQ_surjective _, fun y => by
    simp [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton', mul_comm]⟩ e
  refine ⟨split lv.bc (.inr ⟨TensorProduct R R' F, _, _, inferInstance, _, fr.bc R'⟩), V₂, m₂, V₁, m₁, a, b,
    all (fun Φ => CyclicPatchedModules.IsSplit (Φ.map a) (Φ.map b)) fun Φ sum => isSplit_of fun k => ?_, V₀, m₀, red lv₀ m₁ q⟩
  obtain ⟨_, e, nat⟩ := sum k
  exact (Spl.of (f := a.hom.toLinearMap) (g := b.hom.toLinearMap) i ex ⟨s, LinearMap.ext l⟩).bc.sum (e _ (res _ m₂).1.bc) (e _ (res _ m₁).1.bc) (e _ lv.bc)
    (nat _ _ _ _ ((baseChangeRep R').map a)) (nat _ _ _ _ ((baseChangeRep R').map b))

end PatchedFunctors

end ArtinAllFields.EF.BlockStep₂
