import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Stalk.FlatComplexes
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Rep.StalkComplexes
open ArtinSoluble.R TensorProduct LinearMap Function T2 ArtinSoluble.R.Bundle Glue ArtinSoluble.Cech
variable {R S P I I' G H M M' E E' : Type} [CommRing R] [CommRing S] [Algebra R S] [Group G] {u : R} {f : Fin 5 → R} {m : ℕ}
  [AddCommGroup H] [Module S H] [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M'] [AddCommGroup E] [Module S E]
  [AddCommGroup E'] [Module S E'] {ι : M →ₗ[S] I → G → H} {ι' : M' →ₗ[S] I' → G → H} {N : Subgroup G}

variable (ι) in
def ev : M ⊗[S] E →ₗ[S] I → G → H ⊗[S] E := .pi fun i => .pi fun g => (proj g ∘ₗ proj (φ := fun _ => G → H) i ∘ₗ ι).rTensor E
@[simp] theorem ev_tmul (x) (e : E) (i g) : ev ι (x ⊗ₜ e) i g = ι x i g ⊗ₜ e := rfl

theorem ev_r {F : M →ₗ[S] M'} {i g i' g'} (h : ∀ x, ι' (F x) i' g' = ι x i g) (y) : ev ι' (F.rTensor E y) i' g' = ev ι y i g := by
  induction y <;> simp [*]

theorem ev_l (φ : E →ₗ[S] E') {y o v} (h : ev ι y = push (o ⊗ₜ ·) v) : ev ι (φ.lTensor M y) = push (o ⊗ₜ ·) (push φ v) := by
  have e (y : M ⊗[S] E) (i g) : ev ι (φ.lTensor M y) i g = φ.lTensor H (ev ι y i g) := by induction y <;> simp [*]
  ext; rw [e, h]; rfl

theorem ev_zero {i g} (h : ∀ x, ι x i g = 0) (y : M ⊗[S] E) : ev ι y i g = 0 := by induction y <;> simp [*]

theorem ev_inj [N.FiniteIndex] {Q} (mem : ∀ x, ι x ∈ fn S N Q H) (r : fn S N Q H →ₗ[S] M) (hr : ∀ x, r ⟨_, mem x⟩ = x) : Injective (ev (E := E) ι) := by
  have := Fintype.ofFinite (G ⧸ N)
  obtain ⟨δ, hδ⟩ : ∃ δ : Q × G ⧸ N → H →ₗ[S] fn S N Q H, ∀ a x, (δ a x).1 = tens (delta S a) x :=
    ⟨fun a => codRestrict _ (.pi fun i => .pi fun g => delta S a i g • .id) (isFn_delta (R := S) a).tens, fun _ _ => rfl⟩
  refine LeftInverse.injective (g := fun v => ∑ a, (r ∘ₗ δ a).rTensor E (v a.1 a.2.out)) fun y => ?_
  induction y with
  | zero => simp
  | add x y a b => simpa [Finset.sum_add_distrib] using congr($a + $b)
  | tmul x e =>
    simp only [ev_tmul, rTensor_tmul, ← sum_tmul, LinearMap.comp_apply, ← map_sum]
    exact congrArg (· ⊗ₜ e) ((congrArg r (Subtype.ext (by simpa only [Submodule.coe_sum, hδ] using IsFn.sum_delta (R := S) (mem x)))).trans (hr x))

theorem exists_ev [Module R H] [IsScalarTower R S H] [Module R E] [IsScalarTower R S E] {W : Bundle u P G} {B Q T} (sp : W.SplitOn B N Q T)
    (hH : CLives u H T) (o : H) {v : P ⊕ P → G → E} (h : W.Mem N Q v) : ∃ y, ev (W.completeSections S N Q H).subtype y = push (o ⊗ₜ ·) v := by
  obtain ⟨π, mem, -, -, fix⟩ := sp.exists_complete_equivariant_projector S hH
  induction h with
  | zero => exact ⟨0, by ext; simp⟩
  | add _ _ a b => exact ⟨a.choose + b.choose, by rw [map_add, a.choose_spec, b.choose_spec]; ext; simp [tmul_add]⟩
  | @tens m w x lat fn kill =>
    refine ⟨⟨_, mem (tens w o)⟩ ⊗ₜ x, funext₂ fun i g => ?_⟩
    obtain ⟨z, hz⟩ := mem_pow_smul.1 ((Submodule.Quotient.eq _).1 (congrFun₂ (fix m (tens w o) (.tens lat fn (modPow_kill (modPow u H m o)))) i g))
    change π (tens w o) i g ⊗ₜ x = _
    rw [sub_eq_iff_eq_add.1 hz.symm, add_tmul, smul_tmul, kill, tmul_zero, zero_add]; exact smul_tmul _ _ _

theorem hat_tensor {v : S} {T : Submonoid S} (L : Lives v m T E) :
    Bijective fun e : E => AdicCompletion.of (.span {v}) (LocalizedModule T S) (.mk 1 1) ⊗ₜ[S] e := by
  obtain ⟨ψ, h⟩ := lift_loc (lives_hom L) (toSpanSingleton S _ (.id : E →ₗ[S] E))
  refine ⟨LeftInverse.injective (g := TensorProduct.lift (hatLift ψ (lives_hom L).kill)) fun e => show ψ (.mk 1 1) e = e by simp [h], fun x => ?_⟩
  induction x with
  | zero => exact ⟨0, tmul_zero _ _⟩
  | add _ _ a b => exact ⟨a.choose + b.choose, (tmul_add _ _ _).trans congr($a.choose_spec + $b.choose_spec)⟩
  | tmul x e =>
    obtain ⟨y, z, rfl⟩ := hat_dense x m
    induction y using LocalizedModule.induction_on with | _ s t
    obtain ⟨e, rfl⟩ := (L.bij t t.2).2 e
    refine ⟨s • e, ?_⟩
    beta_reduce
    rw [add_tmul, smul_tmul, L.kill, tmul_zero, add_zero, ← smul_tmul, ← smul_tmul, ← map_smul, ← map_smul, LocalizedModule.smul'_mk,
      LocalizedModule.smul'_mk, ← Submonoid.smul_def, LocalizedModule.mk_cancel, smul_eq_mul, mul_one]

theorem Fl_of_injective_ev {v : S} {T} {ι : M →ₗ[S] I → G → AdicCompletion (.span {v}) (LocalizedModule T S)}
    (h : ∀ (E : Type) [AddCommGroup E] [Module S E], Injective (ev (E := E) ι)) : IsFlatOnLivingModules v T M := fun _ _ _ _ _ _ _ L L' φ inj x y e => h _ <| by
  choose w hw using fun x i g => (hat_tensor L).2 (ev ι x i g)
  have k (x : M ⊗[S] _) := ev_l φ (v := w x) (funext₂ (hw x)).symm
  funext i g
  have eq := (k x).symm.trans ((congrArg _ e).trans (k y))
  rw [← hw, ← hw, @inj (w x i g) (w y i g) ((hat_tensor L').1 (congrFun₂ eq i g))]

variable (S u f) in def unit (i : Fin 5) : (Coeff.hat u f S).M (.of i) := AdicCompletion.of _ (Loc f S S (.of i)) (.mk 1 1)

variable [Module R E] [IsScalarTower R S E] {i : Fin 5} {a b : Datum P G u f}

theorem lives_up (L : Lives u m (.powers (f i)) E) : Lives (algebraMap R S u) m (mon (algebraMap R S ∘ f) (.of i)) E :=
  ⟨by simpa only [← map_pow, algebraMap_smul] using L.kill, by
    rw [mon_map, mon_of]; rintro _ ⟨t, ht, rfl⟩; simpa only [algebraMap_smul] using L.bij t ht⟩

variable (a i) in
def face (A : Coeff u f S) : (a.cx A).X 1 →ₗ[S] a.W.completeSections S a.N (a.faceIndexUnion (.of i)) (A.M (.of i)) := (cechProj (a.cube A) i).f 1

theorem face_map (h : a ≤ b) (g : G) (A : Coeff u f S) (x) {k} (m : k ∈ (a.faceIndexUnion (.of i)).disjSum (a.faceIndexUnion (.of i))) (g') :
    (face i b A ((cxMap h g A.id).f 1 x)).1 k g' = (face i a A x).1 k (g⁻¹ * g') := by
  rw [show face i b A ((cxMap h g A.id).f 1 x) = secMap h le_rfl g .id (A.lives _) (face i a A x) from cechProj_cech (cubeMap h g A.id) i x]
  have := secMap_agree h le_rfl g .id (A.lives _) (face i a A x)
  cases k
  exacts [this.inl _ _, this.inr _ (by simpa using m) _]

theorem computes_face {N : T2 S} (X : N.Res) [Module.Flat S X.P1] [Module.Flat S X.P2] {e : N.Hom (trunc (a.cx (.hat u f S)))} (q : e.IsQuasiIso)
    (red : (truncMap (cxMap (le_refl a) 1 (Coeff.red u f S))).IsRed (algebraMap R S u)) (reg : IsRegular (algebraMap R S u))
    (tC : IsSMulRegular N.C (algebraMap R S u)) (tZ : IsSMulRegular N.Z (algebraMap R S u)) (L : Lives u m (.powers (f i)) E)
    {ι : X.P1 →ₗ[S] P ⊕ P → G → (Coeff.hat u f S).M (.of i)} (hι : ∀ x, (face i a _ (e.c (X.a1 x))).1 = ι x) :
    Injective (X.d0.rTensor E) ∧ (∀ x, X.d1.rTensor E x = 0 → (x ∈ range (X.d0.rTensor E) ↔ ev ι x = 0)) ∧
      ∀ v, a.W.Mem a.N (a.Q i) v → (∀ q g, v (.inl q) g = 0) → ∃ x, X.d1.rTensor E x = 0 ∧ ev ι x = push (unit S u f i ⊗ₜ ·) v := by
  have sp := (Glue.enlargeOn (le_refl a) le_rfl (le_refl (.of i))).split
  have := sp.finiteIndex
  have hH := (Coeff.hat u f S).lives (.of i)
  obtain ⟨π, mem, fix, -⟩ := sp.exists_complete_equivariant_projector S hH
  have iC (E : Type) [AddCommGroup E] [Module S E] := ev_inj (E := E) (ι := (a.W.completeSections S a.N (a.faceIndexUnion (.of i)) ((Coeff.hat u f S).M (.of i))).subtype)
    (fun x => x.2.isFn) (π.codRestrict _ mem ∘ₗ Submodule.subtype _) fun x => Subtype.ext (fix _ x.2)
  have iZ (E : Type) [AddCommGroup E] [Module S E] := ev_inj (E := E) (ι := (fn S a.N (a.faceIndexUnion (.of i)) ((Coeff.hat u f S).M (.of i))).subtype) (·.2) .id fun _ => rfl
  have r := red_piece (a := a) (m := 1) hH ((Coeff.bar u f S).lives _) (red_red _) (by rw [pow_one])
  obtain ⟨h0, h1, h2⟩ := computes (B := { C := _, Z := _, d := a.s (.of i) S ((Coeff.hat u f S).M (.of i)) }) X
    (.comp ⟨face i a _, (cechProj (a.cube (.hat u f S)) i).f 2 ∘ₗ Submodule.subtype _, fun x => ((cechProj (a.cube (.hat u f S)) i).comm 1 x).symm⟩ e)
    reg tC tZ (Fl_of_injective_ev iC) (Fl_of_injective_ev iZ) (r 1) (r 2) (Cx.Hom.comm (pieceMap (le_refl a) le_rfl 1 ((Coeff.red u f S).app _) ((Coeff.bar u f S).lives _)) 1)
    ((congrArg₂ _ (funext fun x => cechProj_cech (cubeMap (le_refl a) 1 (Coeff.red u f S)) i (e.c x))
      (funext fun x => cechProj_cech (cubeMap (le_refl a) 1 (Coeff.red u f S)) i (e.z x).1)).mp
      (Divides.Stalk.isQuasiIsoMod_of q red (a.cechComplex_degree_zero_eq_zero _) (Divides.Stalk.isQuasiIsoAfterInverting_bar a i))) (lives_up L)
  have eq (x) : ev (Submodule.subtype _) (((face i a _ ∘ₗ e.c) ∘ₗ X.a1).rTensor E x) = ev ι x := funext₂ fun _ _ => ev_r (fun x => by rw [← hι]; rfl) x
  refine ⟨h0, fun x h => by rw [← eq, map_eq_zero_iff _ (iC E)]; exact (h1 x h).symm, fun v mem s => ?_⟩
  obtain ⟨y, hy⟩ := exists_ev (S := S) sp hH (unit S u f i) (v := v) (a.probes_of_eq_Q i ▸ mem)
  obtain ⟨x, h, rfl⟩ := h2 y (iZ E (funext₂ fun q g => (ev_r (ι := Submodule.subtype _) (i := Sum.inl q) (g := g) (fun _ => rfl) y).trans (by simp [hy, s])))
  exact ⟨x, h, (eq x).symm.trans hy⟩

end ArtinSoluble.L.Rep.StalkComplexes
