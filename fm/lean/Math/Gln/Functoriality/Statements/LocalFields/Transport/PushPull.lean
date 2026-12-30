import Gln.Functoriality.Statements.LocalFields.Transport.Defs
section
open Matrix MeasureTheory
noncomputable section
namespace LocalFieldTransport
namespace LocalFieldIsoFamily
variable {k : LocalLanglandsLocalField.LF} {x : LocalCorrespondence.LF} {n : ℕ}

def nu (T : Tr k x) : x.Kˣ →* k.Kˣ := Units.map T.c.symm.toMonoidHom
theorem unitsMap_unitsInverse (T : Tr k x) (u : x.Kˣ) : T.un (nu T u) = u := Units.ext (T.c.apply_symm_apply _)
theorem unitsInverse_unitsMap (T : Tr k x) (u : k.Kˣ) : nu T (T.un u) = u := Units.ext (T.c.symm_apply_apply _)
theorem unitsMap_injective (T : Tr k x) : Function.Injective T.un :=
  Function.LeftInverse.injective (unitsInverse_unitsMap T)
def sp (T : Tr k x) (ψ : AddChar k.K Circle) : AddChar x.K Circle :=
  ψ.compAddMonoidHom T.c.symm.toAddMonoidHom
theorem addCharInverse_addCharPullback (T : Tr k x) (ψ : AddChar x.K Circle) : sp T (T.ps ψ) = ψ := by
  ext a
  simp [sp, Tr.ps]
def ri (I : IrreducibleTransport₂) (T : Tr k x) : LocalLanglandsLocalField.Irr k n → LocalCorrespondence.Irr x n :=
  (Equiv.ofBijective _ (I.bij k x T n)).symm
theorem ri_irr_eq_self (I : IrreducibleTransport₂) (T : Tr k x) (σ : LocalCorrespondence.Irr x n) : ri I T (T.irr σ) = σ :=
  (Equiv.ofBijective _ (I.bij k x T n)).symm_apply_apply σ
def wi (W : WeilDeligneTransport₂) (T : Tr k x) : LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep k n → LocalCorrespondence.WD x n :=
  (Equiv.ofBijective _ (W.bij k x T n)).symm
theorem weilDeligneTransport_inverse (W : WeilDeligneTransport₂) (T : Tr k x) (V : LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep k n) : T.wd (wi W T V) = V :=
  (Equiv.ofBijective _ (W.bij k x T n)).apply_symm_apply V

section push
variable {X : LocalLanglandsLocalField.LF → LocalCorrespondence.LF} (S : ∀ k, Tr k (X k))
def pushArtin (a : LocalCorrespondence.ArtinMapFamily) : LocalLanglandsLocalField.ArtinMapFamily₂ := fun k => (nu (S k)).comp ((a (X k)).comp (S k).θ.toMonoidHom)
def pushEpsilon (ε : LocalCorrespondence.EpsilonFactorFunction) : LocalLanglandsLocalField.EpsilonSystem := fun k ψ t => ε (X k) (sp (S k) ψ) (fun w => t ((S k).θ.symm w))
def pushReciprocity (I : IrreducibleTransport₂) (r : LocalCorrespondence.Rec) : LocalLanglandsLocalField.Rec := fun k n σ => (S k).wd (r (X k) n (ri I (S k) σ))
theorem artinCompatible_pushArtin (a : LocalCorrespondence.ArtinMapFamily) (k : LocalLanglandsLocalField.LF) : (S k).ArtinCompatible (pushArtin S a) a := fun _ => unitsMap_unitsInverse _ _
theorem epsilonCompatible_pushEpsilon (ε : LocalCorrespondence.EpsilonFactorFunction) (k : LocalLanglandsLocalField.LF) : (S k).EpsilonCompatible (pushEpsilon S ε) ε := fun ψ t => by
  simp [pushEpsilon, addCharInverse_addCharPullback]
theorem reciprocityCompatible_pushReciprocity (I : IrreducibleTransport₂) (r : LocalCorrespondence.Rec) (k : LocalLanglandsLocalField.LF) : (S k).ReciprocityCompatible (pushReciprocity S I r) r := fun n σ => by
  simp [pushReciprocity, ri_irr_eq_self]
theorem isL_push_artin_epsilon_reciprocity (I : IrreducibleTransport₂) (h3 : ExtensionTransport) (a1 : ArtinMapTransport) (a2 : EpsilonFactorTransport₂) (a3 : PI) (a4 : PLa) (a5 : PLb)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (h : LocalCorrespondence.IsLocalLanglandsData a ε r) :
    LocalLanglandsLocalField.IsLanglandsTriple (pushArtin S a) (pushEpsilon S ε) (pushReciprocity S I r) := by
  obtain ⟨ha, he, hr⟩ := h
  have he' := (LocalCorrespondence.eps_iff _ _).1 he
  have hr' := (LocalCorrespondence.isLLC_iff _ _ _).1 hr
  refine ⟨(LocalLanglandsLocalField.artin_iff₂ _).2 fun k => (a1 k _ (S k) _ a (artinCompatible_pushArtin S a k)).2 (ha _),
    (LocalLanglandsLocalField.eps_iff _ _).2 ⟨fun k => (a2 k _ (S k) _ a _ ε (artinCompatible_pushArtin S a k) (epsilonCompatible_pushEpsilon S ε k)).2 (he'.1 _),
      fun k k' e' => ?_⟩,
    (LocalLanglandsLocalField.isLLC_iff _ _ _).2 fun k => ⟨(a4 k _ (S k) _ a _ r (artinCompatible_pushArtin S a k) (reciprocityCompatible_pushReciprocity S I r k)).2 (hr' _).1,
      (a5 k _ (S k) _ ε _ r (epsilonCompatible_pushEpsilon S ε k) (reciprocityCompatible_pushReciprocity S I r k)).2 (hr' _).2⟩⟩
  obtain ⟨e, he2⟩ := (h3 k k' _ _ (S k) (S k')).2.1 e'
  exact (a3 k k' _ _ (S k) (S k') _ ε e' e (epsilonCompatible_pushEpsilon S ε k) (epsilonCompatible_pushEpsilon S ε k') he2).2 (he'.2 _ _ e)
end push

section pull
variable (t : ∀ x, Σ k, Tr k x)
def pullArtin (a' : LocalLanglandsLocalField.ArtinMapFamily₂) : LocalCorrespondence.ArtinMapFamily := fun x => (t x).2.un.comp ((a' (t x).1).comp (t x).2.θ.symm.toMonoidHom)
def pullEpsilon (ε' : LocalLanglandsLocalField.EpsilonSystem) : LocalCorrespondence.EpsilonFactorFunction := fun x ψ u => ε' (t x).1 ((t x).2.ps ψ) (fun w => u ((t x).2.θ w))
def pullR (W : WeilDeligneTransport₂) (r' : LocalLanglandsLocalField.Rec) : LocalCorrespondence.Rec := fun x n σ => wi W (t x).2 (r' (t x).1 n ((t x).2.irr σ))
variable {t}
theorem artinCompatible_pullArtin (a' : LocalLanglandsLocalField.ArtinMapFamily₂) (T : Tr k x) (h : t x = ⟨k, T⟩) : T.ArtinCompatible a' (pullArtin t a') := by
  have key : ∀ s : Σ k, Tr k x, t x = s → s.2.ArtinCompatible a' (pullArtin t a') := by
    rintro s rfl w
    simp [pullArtin]
  exact key ⟨k, T⟩ h
theorem epsilonCompatible_pullEpsilon (ε' : LocalLanglandsLocalField.EpsilonSystem) (T : Tr k x) (h : t x = ⟨k, T⟩) : T.EpsilonCompatible ε' (pullEpsilon t ε') := by
  have key : ∀ s : Σ k, Tr k x, t x = s → s.2.EpsilonCompatible ε' (pullEpsilon t ε') := by
    rintro s rfl ψ u
    rfl
  exact key ⟨k, T⟩ h
theorem reciprocityCompatible_pull (W : WeilDeligneTransport₂) (r' : LocalLanglandsLocalField.Rec) (T : Tr k x) (h : t x = ⟨k, T⟩) : T.ReciprocityCompatible r' (pullR t W r') := by
  have key : ∀ s : Σ k, Tr k x, t x = s → s.2.ReciprocityCompatible r' (pullR t W r') := by
    rintro s rfl n σ
    exact (weilDeligneTransport_inverse W _ _).symm
  exact key ⟨k, T⟩ h
variable (t)
theorem isArtinMap_pull (a1 : ArtinMapTransport) {a' : LocalLanglandsLocalField.ArtinMapFamily₂} (h : LocalLanglandsLocalField.IsArt a') : LocalCorrespondence.IsArt (pullArtin t a') :=
  (LocalCorrespondence.artin_iff₂ _).2 fun x => (a1 _ x (t x).2 a' _ (artinCompatible_pullArtin a' _ rfl)).1 ((LocalLanglandsLocalField.artin_iff₂ _).1 h _)
theorem pull_eps (h3 : ExtensionTransport) (a2 : EpsilonFactorTransport₂) (a3 : PI) {a' : LocalLanglandsLocalField.ArtinMapFamily₂} {ε' : LocalLanglandsLocalField.EpsilonSystem} (h : LocalLanglandsLocalField.IsEps a' ε') :
    LocalCorrespondence.IsEps (pullArtin t a') (pullEpsilon t ε') := by
  have h' := (LocalLanglandsLocalField.eps_iff _ _).1 h
  refine (LocalCorrespondence.eps_iff _ _).2 ⟨fun x => (a2 _ x (t x).2 a' _ ε' _ (artinCompatible_pullArtin a' _ rfl) (epsilonCompatible_pullEpsilon ε' _ rfl)).1 (h'.1 _),
    fun x y e => ?_⟩
  obtain ⟨e', he⟩ := (h3 _ _ x y (t x).2 (t y).2).1 e
  exact (a3 _ _ x y (t x).2 (t y).2 ε' _ e' e (epsilonCompatible_pullEpsilon ε' _ rfl) (epsilonCompatible_pullEpsilon ε' _ rfl) he).1 (h'.2 _ _ e')
theorem isLocalLanglandsCorrespondence_pull (W : WeilDeligneTransport₂) (a4 : PLa) (a5 : PLb) {a' : LocalLanglandsLocalField.ArtinMapFamily₂} {ε' : LocalLanglandsLocalField.EpsilonSystem} {r' : LocalLanglandsLocalField.Rec}
    (h : LocalLanglandsLocalField.IsLocalLanglandsCorrespondence a' ε' r') : LocalCorrespondence.IsLocalLanglandsCorrespondence (pullArtin t a') (pullEpsilon t ε') (pullR t W r') := by
  have h' := (LocalLanglandsLocalField.isLLC_iff _ _ _).1 h
  exact (LocalCorrespondence.isLLC_iff _ _ _).2 fun x =>
    ⟨(a4 _ x (t x).2 a' _ r' _ (artinCompatible_pullArtin a' _ rfl) (reciprocityCompatible_pull W r' _ rfl)).1 (h' _).1,
      (a5 _ x (t x).2 ε' _ r' _ (epsilonCompatible_pullEpsilon ε' _ rfl) (reciprocityCompatible_pull W r' _ rfl)).1 (h' _).2⟩
theorem isL_pull_artin_epsilon_reciprocity (W : WeilDeligneTransport₂) (h3 : ExtensionTransport) (a1 : ArtinMapTransport) (a2 : EpsilonFactorTransport₂) (a3 : PI) (a4 : PLa) (a5 : PLb)
    {a' : LocalLanglandsLocalField.ArtinMapFamily₂} {ε' : LocalLanglandsLocalField.EpsilonSystem} {r' : LocalLanglandsLocalField.Rec} (h : LocalLanglandsLocalField.IsLanglandsTriple a' ε' r') :
    LocalCorrespondence.IsLocalLanglandsData (pullArtin t a') (pullEpsilon t ε') (pullR t W r') :=
  ⟨isArtinMap_pull t a1 h.1, pull_eps t h3 a2 a3 h.2.1, isLocalLanglandsCorrespondence_pull t W a4 a5 h.2.2⟩
end pull

theorem family (E : TEx) (T : Tr k x) : ∃ t : ∀ x, Σ k, Tr k x, t x = ⟨k, T⟩ := by
  classical
  have h : ∀ y, Nonempty (Σ k, Tr k y) := fun y => by
    obtain ⟨k', ⟨T'⟩⟩ := E.2 y
    exact ⟨⟨k', T'⟩⟩
  exact ⟨Function.update (fun y => (h y).some) x ⟨k, T⟩, Function.update_self ..⟩

theorem isRes_iso {k' : LocalLanglandsLocalField.LF} {e : LocalLanglandsLocalField.Ext k k'} {V V₂ : LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep k n} {U U₂ : LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep k' n}
    (hV : V.Iso V₂) (hU : U.Iso U₂) (h : LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep.IsRes e V U) : LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep.IsRes e V₂ U₂ := by
  obtain ⟨A, hA, hA'⟩ := hV
  obtain ⟨B, hB, hB'⟩ := hU
  obtain ⟨X, hX, hX'⟩ := h
  have inv1 : ∀ M M' : LocalLanglandsLocalField.Mat n, M' * A.val = A.val * M → M * (A⁻¹).val = (A⁻¹).val * M' := by
    intro M M' hM
    have h1 : A.val * (A⁻¹).val = 1 := by simp
    have h2 : (A⁻¹).val * A.val = 1 := by simp
    calc M * (A⁻¹).val = (A⁻¹).val * (A.val * M) * (A⁻¹).val := by
          simp only [← mul_assoc, h2, one_mul]
      _ = (A⁻¹).val * M' := by
          rw [← hM]; simp only [mul_assoc, h1, mul_one]
  refine ⟨B * X * A⁻¹, ?_, fun w' w hw => ?_⟩
  · simp only [Units.val_mul]
    calc U₂.N * (B.val * X.val * (A⁻¹).val) = (U₂.N * B.val) * X.val * (A⁻¹).val := by simp only [mul_assoc]
      _ = B.val * (U.N * X.val) * (A⁻¹).val := by rw [hB]; simp only [mul_assoc]
      _ = B.val * X.val * (V.N * (A⁻¹).val) := by rw [hX]; simp only [mul_assoc]
      _ = B.val * X.val * (A⁻¹).val * V₂.N := by rw [inv1 _ _ hA]; simp only [mul_assoc]
  · simp only [Units.val_mul]
    calc U₂.ρ w' * (B.val * X.val * (A⁻¹).val) = (U₂.ρ w' * B.val) * X.val * (A⁻¹).val := by simp only [mul_assoc]
      _ = B.val * (U.ρ w' * X.val) * (A⁻¹).val := by rw [hB']; simp only [mul_assoc]
      _ = B.val * X.val * (V.ρ w * (A⁻¹).val) := by rw [hX' w' w hw]; simp only [mul_assoc]
      _ = B.val * X.val * (A⁻¹).val * V₂.ρ w := by rw [inv1 _ _ (hA' w)]; simp only [mul_assoc]
end LocalFieldIsoFamily
end LocalFieldTransport
end
end
section
open Matrix MeasureTheory
noncomputable section
namespace LocalFieldTransport
namespace LanglandsDataPushPull
open LocalFieldIsoFamily
variable {k : LocalLanglandsLocalField.LF} {x : LocalCorrespondence.LF}

theorem artin_map_unique (hu : ∀ a a', LocalCorrespondence.IsArt a → LocalCorrespondence.IsArt a' → a = a') (E : TEx) (a1 : ArtinMapTransport)
    (a a' : LocalLanglandsLocalField.ArtinMapFamily₂) (h : LocalLanglandsLocalField.IsArt a) (h' : LocalLanglandsLocalField.IsArt a') : a = a' := by
  funext k
  obtain ⟨x, ⟨T⟩⟩ := E.1 k
  obtain ⟨t, ht⟩ := family E T
  have e := hu _ _ (isArtinMap_pull t a1 h) (isArtinMap_pull t a1 h')
  refine MonoidHom.ext fun w => unitsMap_injective T ?_
  have h1 := artinCompatible_pullArtin a T ht (T.θ.symm (T.θ w))
  have h2 := artinCompatible_pullArtin a' T ht (T.θ.symm (T.θ w))
  simp only [MulEquiv.symm_apply_apply] at h1 h2
  rw [h1, h2, e]

theorem uniqE (hu : ∀ a ε ε', LocalCorrespondence.IsArt a → LocalCorrespondence.IsEps a ε → LocalCorrespondence.IsEps a ε' →
      ∀ x (D : LocalCorrespondence.Ms x) n (V : LocalCorrespondence.WD x n), ε x D.ψ V.tr = ε' x D.ψ V.tr)
    (E : TEx) (W : WeilDeligneTransport₂) (h1 : TM) (h3 : ExtensionTransport) (a1 : ArtinMapTransport) (a2 : EpsilonFactorTransport₂) (a3 : PI)
    (a : LocalLanglandsLocalField.ArtinMapFamily₂) (ε ε' : LocalLanglandsLocalField.EpsilonSystem) (ha : LocalLanglandsLocalField.IsArt a) (he : LocalLanglandsLocalField.IsEps a ε) (he' : LocalLanglandsLocalField.IsEps a ε')
    (k : LocalLanglandsLocalField.LF) (D' : LocalLanglandsLocalField.MeasureData k) (n : ℕ) (V : LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep k n) : ε k D'.ψ V.tr = ε' k D'.ψ V.tr := by
  obtain ⟨x, ⟨T⟩⟩ := E.1 k
  obtain ⟨t, ht⟩ := family E T
  have e := hu _ _ _ (isArtinMap_pull t a1 ha) (pull_eps t h3 a2 a3 he) (pull_eps t h3 a2 a3 he')
  obtain ⟨D, hD, -⟩ := (h1 k x T).2 D'
  obtain ⟨V₀, rfl⟩ := (W.bij k x T n).2 V
  rw [hD, W.tr]
  exact (epsilonCompatible_pullEpsilon ε T ht _ _).trans ((e x D n V₀).trans (epsilonCompatible_pullEpsilon ε' T ht _ _).symm)

theorem reciprocity_unique_up_to_iso (hu : ∀ a ε r a' ε' r', LocalCorrespondence.IsLocalLanglandsData a ε r → LocalCorrespondence.IsLocalLanglandsData a' ε' r' →
      ∀ x n σ, (r x n σ).Iso (r' x n σ))
    (E : TEx) (W : WeilDeligneTransport₂) (I : IrreducibleTransport₂) (h3 : ExtensionTransport) (a1 : ArtinMapTransport) (a2 : EpsilonFactorTransport₂) (a3 : PI) (a4 : PLa) (a5 : PLb)
    (a : LocalLanglandsLocalField.ArtinMapFamily₂) (ε : LocalLanglandsLocalField.EpsilonSystem) (r : LocalLanglandsLocalField.Rec) (a' : LocalLanglandsLocalField.ArtinMapFamily₂) (ε' : LocalLanglandsLocalField.EpsilonSystem) (r' : LocalLanglandsLocalField.Rec)
    (h : LocalLanglandsLocalField.IsLanglandsTriple a ε r) (h' : LocalLanglandsLocalField.IsLanglandsTriple a' ε' r') (k : LocalLanglandsLocalField.LF) (n : ℕ) (σ : LocalLanglandsLocalField.Irr k n) :
    (r k n σ).Iso (r' k n σ) := by
  obtain ⟨x, ⟨T⟩⟩ := E.1 k
  obtain ⟨t, ht⟩ := family E T
  have e := hu _ _ _ _ _ _ (isL_pull_artin_epsilon_reciprocity t W h3 a1 a2 a3 a4 a5 h) (isL_pull_artin_epsilon_reciprocity t W h3 a1 a2 a3 a4 a5 h')
  obtain ⟨σ₀, rfl⟩ := (I.bij k x T n).2 σ
  rw [reciprocityCompatible_pull W r T ht n σ₀, reciprocityCompatible_pull W r' T ht n σ₀]
  exact (W.iso k x T n _ _).2 (e x n σ₀)

theorem henniart_uniqueness_localField (hh : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → LocalCorrespondence.HenniartUniqueness a ε r)
    (E : TEx) (W : WeilDeligneTransport₂) (h3 : ExtensionTransport) (a1 : ArtinMapTransport) (a2 : EpsilonFactorTransport₂) (a3 : PI) (a4 : PLa) (a5 : PLb) (a6 : HenniartUniquenessTransport)
    (a : LocalLanglandsLocalField.ArtinMapFamily₂) (ε : LocalLanglandsLocalField.EpsilonSystem) (r : LocalLanglandsLocalField.Rec) (h : LocalLanglandsLocalField.IsLanglandsTriple a ε r) : LocalLanglandsLocalField.HenniartUniqueness a ε r := by
  refine (LocalLanglandsLocalField.henniart_iff _ _ _).2 fun k => ?_
  obtain ⟨x, ⟨T⟩⟩ := E.1 k
  obtain ⟨t, ht⟩ := family E T
  have hL := isL_pull_artin_epsilon_reciprocity t W h3 a1 a2 a3 a4 a5 h
  exact a6 k x T a _ ε _ r _ (artinCompatible_pullArtin a T ht) (epsilonCompatible_pullEpsilon ε T ht) (reciprocityCompatible_pull W r T ht)
    ((LocalCorrespondence.henniart_iff _ _ _).1 (hh _ _ _ hL) x)

theorem natural_of_isL (hex : ∃ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r) (hn : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → LocalCorrespondence.Natural a ε r)
    (uA : ∀ a a', LocalLanglandsLocalField.IsArt a → LocalLanglandsLocalField.IsArt a' → a = a')
    (uE : ∀ a ε ε', LocalLanglandsLocalField.IsArt a → LocalLanglandsLocalField.IsEps a ε → LocalLanglandsLocalField.IsEps a ε' →
      ∀ x (D : LocalLanglandsLocalField.MeasureData x) n (V : LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep x n), ε x D.ψ V.tr = ε' x D.ψ V.tr)
    (uR : ∀ a ε r a' ε' r', LocalLanglandsLocalField.IsLanglandsTriple a ε r → LocalLanglandsLocalField.IsLanglandsTriple a' ε' r' → ∀ x n σ, (r x n σ).Iso (r' x n σ))
    (E : TEx) (I : IrreducibleTransport₂) (h3 : ExtensionTransport) (a1 : ArtinMapTransport) (a2 : EpsilonFactorTransport₂) (a3 : PI) (a4 : PLa) (a5 : PLb) (a7 : NaturalityTransport)
    (a : LocalLanglandsLocalField.ArtinMapFamily₂) (ε : LocalLanglandsLocalField.EpsilonSystem) (r : LocalLanglandsLocalField.Rec) (h : LocalLanglandsLocalField.IsLanglandsTriple a ε r) : LocalLanglandsLocalField.Natural a ε r := by
  obtain ⟨A, Ee, R, hL⟩ := hex
  choose X hS using E.1
  let S : ∀ k, Tr k (X k) := fun k => (hS k).some
  have hP := isL_push_artin_epsilon_reciprocity S I h3 a1 a2 a3 a4 a5 hL
  have ea : a = pushArtin S A := uA _ _ h.1 hP.1
  subst ea
  have ee := uE _ ε _ h.1 h.2.1 hP.2.1
  refine (LocalLanglandsLocalField.nat_iff _ _ _).2 fun k k' e' => ?_
  obtain ⟨e, he⟩ := (h3 k k' _ _ (S k) (S k')).2.1 e'
  have hN := a7 k k' _ _ (S k) (S k') _ A _ Ee _ R e' e (artinCompatible_pushArtin S A k) (epsilonCompatible_pushEpsilon S Ee k) (reciprocityCompatible_pushReciprocity S I R k)
    (artinCompatible_pushArtin S A k') (epsilonCompatible_pushEpsilon S Ee k') (reciprocityCompatible_pushReciprocity S I R k') he ((LocalCorrespondence.nat_iff _ _ _).1 (hn _ _ _ hL) _ _ e)
  refine ⟨hN.1, fun hd => ⟨fun D D' n V U hb hr => ?_, fun n σ τ j hj => ?_⟩⟩
  · rw [ee k D n V, ee k' D' n U]
    exact (hN.2 hd).1 D D' n V U hb hr
  · exact isRes_iso (uR _ _ _ _ _ _ hP h k n σ) (uR _ _ _ _ _ _ hP h k' n τ) ((hN.2 hd).2 n σ τ j hj)

def img (T : Tr k x) (L : IntermediateField k.K k.Kb) : IntermediateField x.K x.Kb :=
  (L.toSubfield.map T.b.toRingHom).toIntermediateField fun a =>
    ⟨algebraMap k.K k.Kb (T.c.symm a), L.algebraMap_mem _, by
      have := T.comm (T.c.symm a)
      simpa using this⟩
theorem mem_img (T : Tr k x) (L : IntermediateField k.K k.Kb) (z : k.Kb) : T.b z ∈ img T L ↔ z ∈ L := by
  constructor
  · rintro ⟨u, hu, h⟩
    have : u = z := T.b.injective h
    exact this ▸ hu
  · exact fun h => ⟨z, h, rfl⟩
def intermediateImageEquiv (T : Tr k x) (L : IntermediateField k.K k.Kb) : L ≃+* img T L where
  toFun z := ⟨T.b z, (mem_img T L _).2 z.2⟩
  invFun z := ⟨T.b.symm z, (mem_img T L _).1 (by simp)⟩
  left_inv z := by simp
  right_inv z := by simp
  map_mul' a b := by ext; simp
  map_add' a b := by ext; simp
theorem img_fin (T : Tr k x) (L : IntermediateField k.K k.Kb) (h : FiniteDimensional k.K L) :
    FiniteDimensional x.K (img T L) :=
  Module.Finite.of_equiv_equiv T.c (intermediateImageEquiv T L) (by
    ext a
    exact (T.comm a).symm)

theorem san (hA : LocalCorrespondence.All) (hS : LocalCorrespondence.LocalDataNonempty) (E : TEx) (W : WeilDeligneTransport₂) (I : IrreducibleTransport₂) (h1 : TM) (h3 : ExtensionTransport) : LocalLanglandsLocalField.LocalDataExist := by
  refine ⟨fun p _ => ?_, fun k L hL => ?_, fun k => ?_, fun k k' e' w' => ?_⟩
  · obtain ⟨x, c, hc⟩ := hA.1 p
    obtain ⟨k, ⟨T⟩⟩ := E.2 x
    exact ⟨k, T.c.trans c, hc.comp T.c1⟩
  · obtain ⟨x, ⟨T⟩⟩ := E.1 k
    obtain ⟨y, e, he⟩ := hA.2 x (img T L) (img_fin T L hL)
    obtain ⟨k', ⟨T'⟩⟩ := E.2 y
    obtain ⟨e', he'⟩ := (h3 k k' x y T T').1 e
    refine ⟨k', e', fun z => ?_⟩
    rw [← mem_img T L, he]
    have hb := he'.2 z
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨T'.c.symm a, T'.b.injective ?_⟩
      rw [hb, ha, T'.comm, T'.c.apply_symm_apply]
    · rintro ⟨a, ha⟩
      refine ⟨T'.c a, ?_⟩
      rw [← hb, ha, T'.comm]
  · obtain ⟨x, ⟨T⟩⟩ := E.1 k
    obtain ⟨hM, hψ, Φ, hΦ⟩ := hS.1 x
    obtain ⟨D⟩ := hM
    obtain ⟨D', -⟩ := (h1 k x T).1 D
    refine ⟨⟨D'⟩, fun ψ' hc hne => ?_, T.θ.symm Φ, ?_⟩
    · obtain ⟨ψ, rfl⟩ := (I.ps k x T).1.2 ψ'
      have hc0 := ((I.ps k x T).2 ψ).1.1 hc
      have hn0 : ψ ≠ 1 := fun h0 => hne (((I.ps k x T).2 ψ).2.2 h0)
      obtain ⟨D0, rfl⟩ := hψ ψ hc0 hn0
      exact (h1 k x T).1 D0
    · rw [← T.deg, MulEquiv.apply_symm_apply, hΦ]
  · obtain ⟨x, ⟨T⟩⟩ := E.1 k
    obtain ⟨y, ⟨T'⟩⟩ := E.1 k'
    obtain ⟨e, he⟩ := (h3 k k' x y T T').2.1 e'
    have him := ((h3 k k' x y T T').2.2 e' e he).2.2.2.1
    obtain ⟨w₀, hw, hu⟩ := hS.2.1 x y e (T'.θ w')
    refine ⟨T.θ.symm w₀, (him _ _).2 (by simpa using hw), fun w hw' => ?_⟩
    have := hu (T.θ w) ((him _ _).1 hw')
    rw [← this, MulEquiv.symm_apply_apply]

end LanglandsDataPushPull

theorem localLanglands_localField_of_transport (h : LocalCorrespondence.LLC) (E : TEx) (W : WeilDeligneTransport₂) (I : IrreducibleTransport₂) (h1 : TM) (h3 : ExtensionTransport) (a1 : ArtinMapTransport) (a2 : EpsilonFactorTransport₂) (a3 : PI)
    (a4 : PLa) (a5 : PLb) (a6 : HenniartUniquenessTransport) (a7 : NaturalityTransport) : LocalLanglandsLocalField.LocalLanglandsCorrespondence₅ := by
  obtain ⟨hA, hS, hex, uA, uE, uR, hHN⟩ := h
  have uA' := LanglandsDataPushPull.artin_map_unique uA E a1
  have uE' := LanglandsDataPushPull.uniqE uE E W h1 h3 a1 a2 a3
  have uR' := LanglandsDataPushPull.reciprocity_unique_up_to_iso uR E W I h3 a1 a2 a3 a4 a5
  refine ⟨LanglandsDataPushPull.san hA hS E W I h1 h3, ?_, uA', uE', uR', fun a ε r hL => ⟨?_, ?_⟩⟩
  · obtain ⟨A, Ee, R, hL⟩ := hex
    choose X hX using E.1
    exact ⟨_, _, _, LocalFieldIsoFamily.isL_push_artin_epsilon_reciprocity (fun k => (hX k).some) I h3 a1 a2 a3 a4 a5 hL⟩
  · exact LanglandsDataPushPull.henniart_uniqueness_localField (fun a ε r h => (hHN a ε r h).1) E W h3 a1 a2 a3 a4 a5 a6 a ε r hL
  · exact LanglandsDataPushPull.natural_of_isL hex (fun a ε r h => (hHN a ε r h).2) uA' uE' uR' E I h3 a1 a2 a3 a4 a5 a7 a ε r hL
end LocalFieldTransport
end
end
