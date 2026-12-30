import Gln.Functoriality.Statements.Statements.LocalLanglands.LocalFields
import Gln.Functoriality.Statements.Statements.LocalLanglands.Consistency
open Matrix MeasureTheory
noncomputable section
namespace LocalCorrespondence
open LF
def IsArtinMapAt₃ (a : ArtinMapFamily) (x : LF) : Prop := Function.Surjective (a x) ∧ (∀ w, ‖(a x w : x.K)‖ = (x.q : ℝ) ^ deg w) ∧
  ∀ (L : IntermediateField x.K x.Kb) [FiniteDimensional x.K L] [IsAbelianGalois x.K L] (w : x.W),
    (∀ z ∈ L, w.1.1 z = z) ↔ ∃ b : L, (a x w : x.K) = Algebra.norm x.K b
def EpsAt (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (x : LF) : Prop := (∀ (D : Ms x) n (V : WD x n), ε x D.ψ V.tr ≠ 0) ∧
  (∀ (D : Ms x) n m l (V : WD x n) (V' : WD x m) (U : WD x l), U.tr = V.tr + V'.tr →
      ε x D.ψ U.tr = ε x D.ψ V.tr * ε x D.ψ V'.tr) ∧
  (∀ (D : Ms x) (σ τ : Irr x 1) χ (V V' : WD x 1) Φ, σ.IsCentralCharacter χ → τ.IsCentralCharacter 1 → (∀ w, (V.ρ w).det = χ (a x w)) →
      V.IsDual V' → deg Φ = -1 → HasLocalLAndEpsilonFactors D σ τ (V.WeilDeligneLFactorInv Φ) (V'.WeilDeligneLFactorInv Φ) fun s => ε x D.ψ (V.tr * nrm s))
def IndAt (ε : EpsilonFactorFunction) {x y : LF} (e : Ext x y) : Prop := (∀ (D : Ms x) (D' : Ms y) m n (V V' : WD y m) (U U' : WD x n), (∀ b, D'.ψ b = D.ψ (e.tr b)) →
      WD.IsInd (fun _ : Unit => e) (fun _ => V) U → WD.IsInd (fun _ : Unit => e) (fun _ => V') U' →
      ε x D.ψ U.tr * ε y D'.ψ V'.tr = ε x D.ψ U'.tr * ε y D'.ψ V.tr)
def RecBijectionAt (a : ArtinMapFamily) (r : Rec) (x : LF) : Prop := (∀ n (σ τ : Irr x n), σ.Iso τ ↔ (r x n σ).Iso (r x n τ)) ∧
  (∀ n (V : WD x n), ∃ σ, (r x n σ).Iso V) ∧
  (∀ n (σ : Irr x n) ω, σ.IsCentralCharacter ω → ∀ w, ((r x n σ).ρ w).det = ω (a x w)) ∧
  (∀ n (σ τ : Irr x n) (χ : x.Kˣ →* ℂˣ), Continuous χ → σ.IsDetCharacterTwist χ τ → ∃ X : GL (Fin n) ℂ, (r x n τ).N * X.val = X.val * (r x n σ).N ∧
      ∀ w, (r x n τ).ρ w * X.val = (χ (a x w) : ℂ) • (X.val * (r x n σ).ρ w)) ∧
  (∀ n (σ τ : Irr x n), σ.IsDual τ → (r x n σ).IsDual (r x n τ)) ∧
  (∀ n (σ : Irr x n), 0 < n → (σ.SC ↔ (r x n σ).Irr))
def RecPairFactorsAt (ε : EpsilonFactorFunction) (r : Rec) (x : LF) : Prop := (∀ (D : Ms x) n m (σ : Irr x n) (τ : Irr x m) (U U' : WD x (n * m)) Φ, 0 < m → σ.Generic → τ.Generic →
      (r x n σ).IsTensorProductWD (r x m τ) U → U.IsDual U' → deg Φ = -1 → HasLocalLAndEpsilonFactors D σ τ (U.WeilDeligneLFactorInv Φ) (U'.WeilDeligneLFactorInv Φ) (U.eps ε Φ D.ψ)) ∧
  (∀ m n k (σ : Irr x m) (τ : Irr x n), 0 < m → σ.SC → IsQuotientOfInduced (fun _ : Fin (k + 1) => σ) (fun i => i - k / 2) τ →
      (r x m σ).IsSpecialTwist k (r x n τ)) ∧
  (∀ n k (d : Fin k → ℕ) (σ : ∀ i, Irr x (d i)) (t : Fin k → ℝ) (τ : Irr x n), Antitone t →
      (∀ i, (r x _ (σ i)).IsEssentiallyDiscreteParameter (t i)) → IsQuotientOfInduced σ 0 τ → WD.IsSum (fun i => r x _ (σ i)) 0 (r x n τ))
def HenniartUniquenessAt (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) (x : LF) : Prop := ∀ (r' : ∀ n, Irr x n → WD x n),
  (∀ n (σ : Irr x n), 0 < n → σ.SC → (r' n σ).Irr) →
  (∀ (σ : Irr x 1) ω, σ.IsCentralCharacter ω → ∀ w, ((r' 1 σ).ρ w).det = ω (a x w)) →
  (∀ (D : Ms x) n m (σ : Irr x n) (τ : Irr x m) (U U' : WD x (n * m)) Φ, 0 < m → m < n → σ.SC → τ.SC →
    (r' n σ).IsTensorProductWD (r' m τ) U → U.IsDual U' → deg Φ = -1 → HasLocalLAndEpsilonFactors D σ τ (U.WeilDeligneLFactorInv Φ) (U'.WeilDeligneLFactorInv Φ) (U.eps ε Φ D.ψ)) →
  ∀ n (σ : Irr x n), 0 < n → σ.SC → (r' n σ).Iso (r x n σ)
def NatAt (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) {x y : LF} (e : Ext x y) : Prop :=
  (∀ w' w, e.Im w' w → (a x w : x.K) = e.nm (a y w')) ∧ (e.deg = 1 →
    (∀ (D : Ms x) (D' : Ms y) n (V : WD x n) (U : WD y n), (∀ b, D.ψ b = D'.ψ (e.f b)) → WD.IsRes e V U →
      ε x D.ψ V.tr = ε y D'.ψ U.tr) ∧
    ∀ n (σ : Irr x n) (τ : Irr y n) (j : σ.V ≃ₗ[ℂ] τ.V),
      (∀ g b, j (σ.π g b) = τ.π (GeneralLinearGroup.map e.f g) (j b)) → WD.IsRes e (r x n σ) (r y n τ))
theorem artin_iff₂ (a : ArtinMapFamily) : IsArt a ↔ ∀ x, IsArtinMapAt₃ a x := Iff.rfl
theorem eps_iff (a : ArtinMapFamily) (ε : EpsilonFactorFunction) : IsEps a ε ↔ (∀ x, EpsAt a ε x) ∧ ∀ x y (e : Ext x y), IndAt ε e :=
  ⟨fun h => ⟨fun x => ⟨h.ne x, h.add x, h.one x⟩, h.ind⟩,
    fun h => ⟨fun x => (h.1 x).1, fun x => (h.1 x).2.1, h.2, fun x => (h.1 x).2.2⟩⟩
theorem isLLC_iff (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : IsLocalLanglandsCorrespondence a ε r ↔ ∀ x, RecBijectionAt a r x ∧ RecPairFactorsAt ε r x :=
  ⟨fun h x => ⟨⟨h.inj x, h.surj x, h.cc x, h.tw x, h.dual x, h.sc x⟩, h.pair x, h.seg x, h.lang x⟩,
    fun h => ⟨fun x => (h x).1.1, fun x => (h x).1.2.1, fun x => (h x).1.2.2.1, fun x => (h x).1.2.2.2.1,
      fun x => (h x).1.2.2.2.2.1, fun x => (h x).2.1, fun x => (h x).1.2.2.2.2.2, fun x => (h x).2.2.1, fun x => (h x).2.2.2⟩⟩
theorem henniart_iff (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : HenniartUniqueness a ε r ↔ ∀ x, HenniartUniquenessAt a ε r x := Iff.rfl
theorem nat_iff (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Natural a ε r ↔ ∀ x y (e : Ext x y), NatAt a ε r e := Iff.rfl
end LocalCorrespondence
namespace LocalLanglandsLocalField
open LF
def IsArtinMapAtField (a : ArtinMapFamily₂) (x : LF) : Prop := Function.Surjective (a x) ∧ (∀ w, x.ab (a x w) = (x.q : ℝ) ^ deg w) ∧
  ∀ (L : IntermediateField x.K x.Kb) [FiniteDimensional x.K L] [IsAbelianGalois x.K L] (w : x.W),
    (∀ z ∈ L, w.1.1 z = z) ↔ ∃ b : L, (a x w : x.K) = Algebra.norm x.K b
def EpsAt (a : ArtinMapFamily₂) (ε : EpsilonSystem) (x : LF) : Prop := (∀ (D : MeasureData x) n (V : FrobeniusSemisimpleWeilDeligneRep x n), ε x D.ψ V.tr ≠ 0) ∧
  (∀ (D : MeasureData x) n m l (V : FrobeniusSemisimpleWeilDeligneRep x n) (V' : FrobeniusSemisimpleWeilDeligneRep x m) (U : FrobeniusSemisimpleWeilDeligneRep x l), U.tr = V.tr + V'.tr →
      ε x D.ψ U.tr = ε x D.ψ V.tr * ε x D.ψ V'.tr) ∧
  (∀ (D : MeasureData x) (σ τ : Irr x 1) χ (V V' : FrobeniusSemisimpleWeilDeligneRep x 1) Φ, σ.IsCentralCharacter₂ χ → τ.IsCentralCharacter₂ 1 → (∀ w, (V.ρ w).det = χ (a x w)) →
      V.IsDual V' → deg Φ = -1 → HasLAndEpsilonFactors D σ τ (V.InverseLFactor Φ) (V'.InverseLFactor Φ) fun s => ε x D.ψ (V.tr * weilNormComplexPow s))
def IndAt (ε : EpsilonSystem) {x y : LF} (e : Ext x y) : Prop := (∀ (D : MeasureData x) (D' : MeasureData y) m n (V V' : FrobeniusSemisimpleWeilDeligneRep y m) (U U' : FrobeniusSemisimpleWeilDeligneRep x n), (∀ b, D'.ψ b = D.ψ (e.tr b)) →
      FrobeniusSemisimpleWeilDeligneRep.IsInd (fun _ : Unit => e) (fun _ => V) U → FrobeniusSemisimpleWeilDeligneRep.IsInd (fun _ : Unit => e) (fun _ => V') U' →
      ε x D.ψ U.tr * ε y D'.ψ V'.tr = ε x D.ψ U'.tr * ε y D'.ψ V.tr)
def RecBijectionAt (a : ArtinMapFamily₂) (r : Rec) (x : LF) : Prop := (∀ n (σ τ : Irr x n), σ.Iso τ ↔ (r x n σ).Iso (r x n τ)) ∧
  (∀ n (V : FrobeniusSemisimpleWeilDeligneRep x n), ∃ σ, (r x n σ).Iso V) ∧
  (∀ n (σ : Irr x n) ω, σ.IsCentralCharacter₂ ω → ∀ w, ((r x n σ).ρ w).det = ω (a x w)) ∧
  (∀ n (σ τ : Irr x n) (χ : x.Kˣ →* ℂˣ), Continuous χ → σ.IsTwistByCharacter χ τ → ∃ X : GL (Fin n) ℂ, (r x n τ).N * X.val = X.val * (r x n σ).N ∧
      ∀ w, (r x n τ).ρ w * X.val = (χ (a x w) : ℂ) • (X.val * (r x n σ).ρ w)) ∧
  (∀ n (σ τ : Irr x n), σ.IsDual τ → (r x n σ).IsDual (r x n τ)) ∧
  (∀ n (σ : Irr x n), 0 < n → (σ.IsSupercuspidalRep₂ ↔ (r x n σ).Irr))
def RecPairFactorsAt (ε : EpsilonSystem) (r : Rec) (x : LF) : Prop := (∀ (D : MeasureData x) n m (σ : Irr x n) (τ : Irr x m) (U U' : FrobeniusSemisimpleWeilDeligneRep x (n * m)) Φ, 0 < m → σ.Generic → τ.Generic →
      (r x n σ).IsTensorProduct₂ (r x m τ) U → U.IsDual U' → deg Φ = -1 → HasLAndEpsilonFactors D σ τ (U.InverseLFactor Φ) (U'.InverseLFactor Φ) (U.weilDeligneEpsilon ε Φ D.ψ)) ∧
  (∀ m n k (σ : Irr x m) (τ : Irr x n), 0 < m → σ.IsSupercuspidalRep₂ → IsQuotientOfInduced₂ (fun _ : Fin (k + 1) => σ) (fun i => i - k / 2) τ →
      (r x m σ).IsTensorSpecial k (r x n τ)) ∧
  (∀ n k (d : Fin k → ℕ) (σ : ∀ i, Irr x (d i)) (t : Fin k → ℝ) (τ : Irr x n), Antitone t →
      (∀ i, (r x _ (σ i)).IsEssSquareIntegrableParameter (t i)) → IsQuotientOfInduced₂ σ 0 τ → FrobeniusSemisimpleWeilDeligneRep.IsSum (fun i => r x _ (σ i)) 0 (r x n τ))
def HenniartUniquenessAt (a : ArtinMapFamily₂) (ε : EpsilonSystem) (r : Rec) (x : LF) : Prop := ∀ (r' : ∀ n, Irr x n → FrobeniusSemisimpleWeilDeligneRep x n),
  (∀ n (σ : Irr x n), 0 < n → σ.IsSupercuspidalRep₂ → (r' n σ).Irr) →
  (∀ (σ : Irr x 1) ω, σ.IsCentralCharacter₂ ω → ∀ w, ((r' 1 σ).ρ w).det = ω (a x w)) →
  (∀ (D : MeasureData x) n m (σ : Irr x n) (τ : Irr x m) (U U' : FrobeniusSemisimpleWeilDeligneRep x (n * m)) Φ, 0 < m → m < n → σ.IsSupercuspidalRep₂ → τ.IsSupercuspidalRep₂ →
    (r' n σ).IsTensorProduct₂ (r' m τ) U → U.IsDual U' → deg Φ = -1 → HasLAndEpsilonFactors D σ τ (U.InverseLFactor Φ) (U'.InverseLFactor Φ) (U.weilDeligneEpsilon ε Φ D.ψ)) →
  ∀ n (σ : Irr x n), 0 < n → σ.IsSupercuspidalRep₂ → (r' n σ).Iso (r x n σ)
def NatAt (a : ArtinMapFamily₂) (ε : EpsilonSystem) (r : Rec) {x y : LF} (e : Ext x y) : Prop :=
  (∀ w' w, e.Im w' w → (a x w : x.K) = e.nm (a y w')) ∧ (e.deg = 1 →
    (∀ (D : MeasureData x) (D' : MeasureData y) n (V : FrobeniusSemisimpleWeilDeligneRep x n) (U : FrobeniusSemisimpleWeilDeligneRep y n), (∀ b, D.ψ b = D'.ψ (e.f b)) → FrobeniusSemisimpleWeilDeligneRep.IsRes e V U →
      ε x D.ψ V.tr = ε y D'.ψ U.tr) ∧
    ∀ n (σ : Irr x n) (τ : Irr y n) (j : σ.V ≃ₗ[ℂ] τ.V),
      (∀ g b, j (σ.π g b) = τ.π (GeneralLinearGroup.map e.f g) (j b)) → FrobeniusSemisimpleWeilDeligneRep.IsRes e (r x n σ) (r y n τ))
theorem artin_iff₂ (a : ArtinMapFamily₂) : IsArt a ↔ ∀ x, IsArtinMapAtField a x := Iff.rfl
theorem eps_iff (a : ArtinMapFamily₂) (ε : EpsilonSystem) : IsEps a ε ↔ (∀ x, EpsAt a ε x) ∧ ∀ x y (e : Ext x y), IndAt ε e :=
  ⟨fun h => ⟨fun x => ⟨h.ne x, h.add x, h.one x⟩, h.ind⟩,
    fun h => ⟨fun x => (h.1 x).1, fun x => (h.1 x).2.1, h.2, fun x => (h.1 x).2.2⟩⟩
theorem isLLC_iff (a : ArtinMapFamily₂) (ε : EpsilonSystem) (r : Rec) : IsLocalLanglandsCorrespondence a ε r ↔ ∀ x, RecBijectionAt a r x ∧ RecPairFactorsAt ε r x :=
  ⟨fun h x => ⟨⟨h.inj x, h.surj x, h.cc x, h.tw x, h.dual x, h.sc x⟩, h.pair x, h.seg x, h.lang x⟩,
    fun h => ⟨fun x => (h x).1.1, fun x => (h x).1.2.1, fun x => (h x).1.2.2.1, fun x => (h x).1.2.2.2.1,
      fun x => (h x).1.2.2.2.2.1, fun x => (h x).2.1, fun x => (h x).1.2.2.2.2.2, fun x => (h x).2.2.1, fun x => (h x).2.2.2⟩⟩
theorem henniart_iff (a : ArtinMapFamily₂) (ε : EpsilonSystem) (r : Rec) : HenniartUniqueness a ε r ↔ ∀ x, HenniartUniquenessAt a ε r x := Iff.rfl
theorem nat_iff (a : ArtinMapFamily₂) (ε : EpsilonSystem) (r : Rec) : Natural a ε r ↔ ∀ x y (e : Ext x y), NatAt a ε r e := Iff.rfl
end LocalLanglandsLocalField
namespace LocalFieldTransport
variable {k k' : LocalLanglandsLocalField.LF} {x y : LocalCorrespondence.LF} {l m n : ℕ}
structure Tr (k : LocalLanglandsLocalField.LF) (x : LocalCorrespondence.LF) where
  c : k.K ≃+* x.K
  c1 : Continuous c
  c2 : Continuous c.symm
  ab : ∀ a, ‖c a‖ = k.ab a
  int : ∀ a, a ∈ k.O ↔ ‖c a‖ ≤ 1
  q : k.q = x.q
  b : k.Kb ≃+* x.Kb
  comm : ∀ a, b (algebraMap _ _ a) = algebraMap _ _ (c a)
  θ : k.W ≃* x.W
  eq : ∀ w z, b (w.1.1 z) = (θ w).1.1 (b z)
  deg : ∀ w, LocalCorrespondence.LF.deg (θ w) = LocalLanglandsLocalField.LF.deg w
  t1 : Continuous θ
  t2 : Continuous θ.symm
def ValuationPreservedByHomeomorphicIso : Prop := ∀ (k : LocalLanglandsLocalField.LF) (x : LocalCorrespondence.LF) (c : k.K ≃+* x.K), Continuous c → Continuous c.symm →
  (∀ a, ‖c a‖ = k.ab a) ∧ (∀ a, a ∈ k.O ↔ ‖c a‖ ≤ 1) ∧ k.q = x.q
def FieldIsoExtendsToWeilGroup : Prop := ∀ (k : LocalLanglandsLocalField.LF) (x : LocalCorrespondence.LF) (c : k.K ≃+* x.K), k.q = x.q → ∃ (b : k.Kb ≃+* x.Kb) (θ : k.W ≃* x.W),
  (∀ a, b (algebraMap _ _ a) = algebraMap _ _ (c a)) ∧ (∀ w z, b (w.1.1 z) = (θ w).1.1 (b z)) ∧
  (∀ w, LocalCorrespondence.LF.deg (θ w) = LocalLanglandsLocalField.LF.deg w) ∧ Continuous θ ∧ Continuous θ.symm
def TEx : Prop := (∀ k, ∃ x, Nonempty (Tr k x)) ∧ ∀ x, ∃ k, Nonempty (Tr k x)
namespace Tr
variable (T : Tr k x)
theorem nrm (s : ℂ) (w : k.W) : LocalCorrespondence.LF.nrm s (T.θ w) = LocalLanglandsLocalField.LF.weilNormComplexPow s w := by
  rw [LocalCorrespondence.LF.nrm, LocalLanglandsLocalField.LF.weilNormComplexPow, T.deg, T.q]
def wd (V : LocalCorrespondence.WD x n) : LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep k n where
  ρ := V.ρ.comp T.θ.toMonoidHom
  N := V.N
  smooth := V.smooth.preimage T.t1
  nil := V.nil
  rel w := T.nrm 1 w ▸ V.rel (T.θ w)
  ss w := V.ss (T.θ w)
def gm (n : ℕ) : k.G n →* x.G n := GeneralLinearGroup.map T.c.toRingHom
def mg (n : ℕ) : x.G n →* k.G n := GeneralLinearGroup.map T.c.symm.toRingHom
theorem glMap_glInverse (g : x.G n) : T.gm n (T.mg n g) = g := Units.ext (Matrix.ext fun a b => T.c.apply_symm_apply _)
theorem mg_gm_eq_self (g : k.G n) : T.mg n (T.gm n g) = g := Units.ext (Matrix.ext fun a b => T.c.symm_apply_apply _)
theorem gm_cont : Continuous (T.gm n) := Continuous.units_map _ (continuous_id.matrix_map T.c1)
theorem continuous_mg : Continuous (T.mg n) := Continuous.units_map _ (continuous_id.matrix_map T.c2)
def irr (σ : LocalCorrespondence.Irr x n) : LocalLanglandsLocalField.Irr k n where
  V := σ.V
  π := σ.π.comp (T.gm n)
  smooth a := (σ.smooth a).preimage T.gm_cont
  irr := by
    have h := σ.irr
    let e : Subrepresentation (σ.π.comp (T.gm n)) ≃o Subrepresentation σ.π :=
      { toFun := fun S => ⟨S.toSubmodule, fun g v hv => T.glMap_glInverse g ▸ S.apply_mem_toSubmodule (T.mg n g) hv⟩
        invFun := fun S => ⟨S.toSubmodule, fun g v hv => S.apply_mem_toSubmodule (T.gm n g) hv⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
    exact e.isSimpleOrder
def ps (ψ : AddChar x.K Circle) : AddChar k.K Circle := ψ.compAddMonoidHom T.c.toAddMonoidHom
def un : k.Kˣ →* x.Kˣ := Units.map T.c.toMonoidHom
def ArtinCompatible (a' : LocalLanglandsLocalField.ArtinMapFamily₂) (a : LocalCorrespondence.ArtinMapFamily) : Prop := ∀ w, T.un (a' k w) = a x (T.θ w)
def EpsilonCompatible (ε' : LocalLanglandsLocalField.EpsilonSystem) (ε : LocalCorrespondence.EpsilonFactorFunction) : Prop := ∀ ψ t, ε' k (T.ps ψ) (fun w => t (T.θ w)) = ε x ψ t
def ReciprocityCompatible (r' : LocalLanglandsLocalField.Rec) (r : LocalCorrespondence.Rec) : Prop := ∀ n σ, r' k n (T.irr σ) = T.wd (r x n σ)
def ExtensionCompatible (T' : Tr k' y) (e' : LocalLanglandsLocalField.Ext k k') (e : LocalCorrespondence.Ext x y) : Prop :=
  (∀ a, T'.c (e'.f a) = e.f (T.c a)) ∧ ∀ z, T'.b (e'.b z) = e.b (T.b z)
end Tr
structure WeilDeligneTransport₂ : Prop where
  bij : ∀ k x (T : Tr k x) n, Function.Bijective (T.wd : LocalCorrespondence.WD x n → _)
  tr : ∀ k x (T : Tr k x) n (V : LocalCorrespondence.WD x n), (T.wd V).tr = fun w => V.tr (T.θ w)
  irr : ∀ k x (T : Tr k x) n (V : LocalCorrespondence.WD x n), (T.wd V).Irr ↔ V.Irr
  sum : ∀ k x (T : Tr k x) (ι : Type) [Fintype ι] (d : ι → ℕ) (V : ∀ i, LocalCorrespondence.WD x (d i)) s n (U : LocalCorrespondence.WD x n),
    LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep.IsSum (fun i => T.wd (V i)) s (T.wd U) ↔ LocalCorrespondence.WD.IsSum V s U
  iso : ∀ k x (T : Tr k x) n (V U : LocalCorrespondence.WD x n), (T.wd V).Iso (T.wd U) ↔ V.Iso U
  ten : ∀ k x (T : Tr k x) n m l (V : LocalCorrespondence.WD x n) (V' : LocalCorrespondence.WD x m) (U : LocalCorrespondence.WD x l),
    (T.wd V).IsTensorProduct₂ (T.wd V') (T.wd U) ↔ V.IsTensorProductWD V' U
  dual : ∀ k x (T : Tr k x) n (V U : LocalCorrespondence.WD x n), (T.wd V).IsDual (T.wd U) ↔ V.IsDual U
  sp : ∀ k x (T : Tr k x) j m n (V : LocalCorrespondence.WD x m) (U : LocalCorrespondence.WD x n), (T.wd V).IsTensorSpecial j (T.wd U) ↔ V.IsSpecialTwist j U
  ess : ∀ k x (T : Tr k x) n (U : LocalCorrespondence.WD x n) t, (T.wd U).IsEssSquareIntegrableParameter t ↔ U.IsEssentiallyDiscreteParameter t
  linv : ∀ k x (T : Tr k x) n (V : LocalCorrespondence.WD x n) Φ, (T.wd V).InverseLFactor Φ = V.WeilDeligneLFactorInv (T.θ Φ)
  eps : ∀ k x (T : Tr k x) ε' ε n (V : LocalCorrespondence.WD x n) Φ ψ, T.EpsilonCompatible ε' ε → (T.wd V).weilDeligneEpsilon ε' Φ (T.ps ψ) = V.eps ε (T.θ Φ) ψ
structure IrreducibleTransport₂ : Prop where
  bij : ∀ k x (T : Tr k x) n, Function.Bijective (T.irr : LocalCorrespondence.Irr x n → _)
  ps : ∀ k x (T : Tr k x), Function.Bijective T.ps ∧ ∀ ψ, (Continuous (T.ps ψ) ↔ Continuous ψ) ∧ (T.ps ψ = 1 ↔ ψ = 1)
  un : ∀ k x (T : Tr k x), Function.Bijective T.un ∧ (Function.Bijective fun χ : x.Kˣ →* ℂˣ => χ.comp T.un) ∧
    ∀ χ : x.Kˣ →* ℂˣ, Continuous (χ.comp T.un) ↔ Continuous χ
  tw : ∀ k x (T : Tr k x) n (σ τ : LocalCorrespondence.Irr x n) χ, (T.irr σ).IsTwistByCharacter (χ.comp T.un) (T.irr τ) ↔ σ.IsDetCharacterTwist χ τ
  iso : ∀ k x (T : Tr k x) n (σ τ : LocalCorrespondence.Irr x n), (T.irr σ).Iso (T.irr τ) ↔ σ.Iso τ
  dual : ∀ k x (T : Tr k x) n (σ τ : LocalCorrespondence.Irr x n), (T.irr σ).IsDual (T.irr τ) ↔ σ.IsDual τ
  cc : ∀ k x (T : Tr k x) n (σ : LocalCorrespondence.Irr x n) ω, (T.irr σ).IsCentralCharacter₂ (ω.comp T.un) ↔ σ.IsCentralCharacter ω
  sc : ∀ k x (T : Tr k x) n (σ : LocalCorrespondence.Irr x n), (T.irr σ).IsSupercuspidalRep₂ ↔ σ.SC
  wh : ∀ k x (T : Tr k x) n (σ : LocalCorrespondence.Irr x n) ψ, (T.irr σ).LocalWhittakerModel (T.ps ψ) = (fun W => W ∘ T.gm n) '' σ.Wh ψ
  gen : ∀ k x (T : Tr k x) n (σ : LocalCorrespondence.Irr x n), (T.irr σ).Generic ↔ σ.Generic
def QuotientTransport : Prop := ∀ k x (T : Tr k x) n r (d : Fin r → ℕ) (σ : ∀ i, LocalCorrespondence.Irr x (d i)) z (τ : LocalCorrespondence.Irr x n),
  LocalLanglandsLocalField.IsQuotientOfInduced₂ (fun i => T.irr (σ i)) z (T.irr τ) ↔ LocalCorrespondence.IsQuotientOfInduced σ z τ
def TM : Prop := ∀ k x (T : Tr k x), (∀ D : LocalCorrespondence.Ms x, ∃ D' : LocalLanglandsLocalField.MeasureData k, D'.ψ = T.ps D.ψ) ∧
  ∀ D' : LocalLanglandsLocalField.MeasureData k, ∃ D : LocalCorrespondence.Ms x, D'.ψ = T.ps D.ψ ∧ (∀ m (f : x.G m → ℂ), LocalLanglandsLocalField.unipotentQuotientIntegral D' (f ∘ T.gm m) = LocalCorrespondence.iwasawaIntegral₂ D f) ∧
    ∀ (ι : Type) [Fintype ι] (f : (ι → x.K) → ℂ),
      (∫ u : ι → k.K, f (fun i => T.c (u i)) ∂Measure.pi fun _ => D'.dx) = ∫ u, f u ∂Measure.pi fun _ => D.dx
def LocalFactorTransport₂ : Prop := ∀ k x (T : Tr k x) (D' : LocalLanglandsLocalField.MeasureData k) (D : LocalCorrespondence.Ms x), D'.ψ = T.ps D.ψ → ∀ n m (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m) P Pd ε,
  LocalLanglandsLocalField.HasLAndEpsilonFactors D' (T.irr σ) (T.irr τ) P Pd ε ↔ LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ P Pd ε
def ExtensionTransport : Prop := ∀ k k' x y (T : Tr k x) (T' : Tr k' y), (∀ e, ∃ e', T.ExtensionCompatible T' e' e) ∧ (∀ e', ∃ e, T.ExtensionCompatible T' e' e) ∧
  ∀ e' e, T.ExtensionCompatible T' e' e → e'.deg = e.deg ∧ (∀ a, T.c (e'.tr a) = e.tr (T'.c a)) ∧ (∀ a, T.c (e'.nm a) = e.nm (T'.c a)) ∧
    (∀ w' w, e'.Im w' w ↔ e.Im (T'.θ w') (T.θ w)) ∧
    (∀ n (V : LocalCorrespondence.WD x n) (U : LocalCorrespondence.WD y n), LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep.IsRes e' (T.wd V) (T'.wd U) ↔ LocalCorrespondence.WD.IsRes e V U) ∧
    ∀ m n (V : LocalCorrespondence.WD y m) (U : LocalCorrespondence.WD x n), LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep.IsInd (fun _ : Unit => e') (fun _ => T'.wd V) (T.wd U) ↔
      LocalCorrespondence.WD.IsInd (fun _ : Unit => e) (fun _ => V) U
def ArtinMapTransport : Prop := ∀ k x (T : Tr k x) a' a, T.ArtinCompatible a' a → (LocalLanglandsLocalField.IsArtinMapAtField a' k ↔ LocalCorrespondence.IsArtinMapAt₃ a x)
def EpsilonFactorTransport₂ : Prop := ∀ k x (T : Tr k x) a' a ε' ε, T.ArtinCompatible a' a → T.EpsilonCompatible ε' ε → (LocalLanglandsLocalField.EpsAt a' ε' k ↔ LocalCorrespondence.EpsAt a ε x)
def PI : Prop := ∀ k k' x y (T : Tr k x) (T' : Tr k' y) ε' ε e' e, T.EpsilonCompatible ε' ε → T'.EpsilonCompatible ε' ε → T.ExtensionCompatible T' e' e →
  (LocalLanglandsLocalField.IndAt ε' e' ↔ LocalCorrespondence.IndAt ε e)
def PLa : Prop := ∀ k x (T : Tr k x) a' a r' r, T.ArtinCompatible a' a → T.ReciprocityCompatible r' r → (LocalLanglandsLocalField.RecBijectionAt a' r' k ↔ LocalCorrespondence.RecBijectionAt a r x)
def PLb : Prop := ∀ k x (T : Tr k x) ε' ε r' r, T.EpsilonCompatible ε' ε → T.ReciprocityCompatible r' r → (LocalLanglandsLocalField.RecPairFactorsAt ε' r' k ↔ LocalCorrespondence.RecPairFactorsAt ε r x)
def HenniartUniquenessTransport : Prop := ∀ k x (T : Tr k x) a' a ε' ε r' r, T.ArtinCompatible a' a → T.EpsilonCompatible ε' ε → T.ReciprocityCompatible r' r →
  LocalCorrespondence.HenniartUniquenessAt a ε r x → LocalLanglandsLocalField.HenniartUniquenessAt a' ε' r' k
def NaturalityTransport : Prop := ∀ k k' x y (T : Tr k x) (T' : Tr k' y) a' a ε' ε r' r e' e, T.ArtinCompatible a' a → T.EpsilonCompatible ε' ε → T.ReciprocityCompatible r' r →
  T'.ArtinCompatible a' a → T'.EpsilonCompatible ε' ε → T'.ReciprocityCompatible r' r → T.ExtensionCompatible T' e' e → LocalCorrespondence.NatAt a ε r e → LocalLanglandsLocalField.NatAt a' ε' r' e'
end LocalFieldTransport
end
