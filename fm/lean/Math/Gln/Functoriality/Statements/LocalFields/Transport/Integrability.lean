import Gln.Functoriality.Statements.LocalFields.Transport.HarrisTaylorDefs
import Gln.Functoriality.Statements.LocalFields.Transport.HenniartUniqueness
open Matrix MeasureTheory
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalFieldTransport
namespace PairFactorsLpTransport
variable {k : LocalLanglandsLocalField.LF} {x : LocalCorrespondence.LF} {n m : ℕ}

theorem fex (I : IrreducibleTransport₂) (T : Tr k x) {j : ℕ} (d : Fin j → ℕ) (P : (∀ i, LocalLanglandsLocalField.Irr k (d i)) → Prop) :
    (∃ σ, P σ) ↔ ∃ σ : ∀ i, LocalCorrespondence.Irr x (d i), P (fun i => T.irr (σ i)) := by
  refine ⟨fun ⟨σ, h⟩ => ?_, fun ⟨σ, h⟩ => ⟨_, h⟩⟩
  choose σ₀ hσ using fun i => (I.bij k x T (d i)).2 (σ i)
  have e : (fun i => T.irr (σ₀ i)) = σ := funext hσ
  exact ⟨σ₀, e ▸ h⟩

theorem det_gm (T : Tr k x) (g : k.G n) :
    GeneralLinearGroup.det (T.gm n g) = T.un (GeneralLinearGroup.det g) := Units.ext (by
  show (T.c.toRingHom.mapMatrix g.val).det = T.c.toRingHom g.val.det
  exact (RingHom.map_det _ _).symm)

theorem det_glInverse_eq_one (T : Tr k x) (g : x.G n) (h : GeneralLinearGroup.det g = 1) :
    GeneralLinearGroup.det (T.mg n g) = 1 := by
  refine Units.map_injective (f := T.c.toMonoidHom) T.c.injective ?_
  show T.un _ = T.un 1
  rw [← det_gm, T.glMap_glInverse, h, map_one]

theorem det_glMap_eq_one (T : Tr k x) (g : k.G n) (h : GeneralLinearGroup.det g = 1) :
    GeneralLinearGroup.det (T.gm n g) = 1 := by
  rw [det_gm, h, map_one]

def ge (T : Tr k x) (n : ℕ) : (GeneralLinearGroup.det : k.G n →* k.Kˣ).ker ≃ₜ* (GeneralLinearGroup.det : x.G n →* x.Kˣ).ker where
  toFun h := ⟨T.gm n h.1, MonoidHom.mem_ker.2 (det_glMap_eq_one T h.1 (MonoidHom.mem_ker.1 h.2))⟩
  invFun h := ⟨T.mg n h.1, MonoidHom.mem_ker.2 (det_glInverse_eq_one T h.1 (MonoidHom.mem_ker.1 h.2))⟩
  left_inv h := Subtype.ext (T.mg_gm_eq_self h.1)
  right_inv h := Subtype.ext (T.glMap_glInverse h.1)
  map_mul' a b := Subtype.ext (map_mul _ _ _)
  continuous_toFun := (T.gm_cont.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (T.continuous_mg.comp continuous_subtype_val).subtype_mk _

theorem lp_iff (T : Tr k x) (σ : LocalCorrespondence.Irr x n) (S : Set ℝ) : (T.irr σ).IsUnitaryWithCoefficientsInLp S ↔ σ.HasMatrixCoefficientsInLp S := by
  have : BorelSpace (GeneralLinearGroup.det : k.G n →* k.Kˣ).ker := ⟨rfl⟩
  have : BorelSpace (GeneralLinearGroup.det : x.G n →* x.Kˣ).ker := ⟨rfl⟩
  constructor
  · rintro ⟨B, u1, u2, u3, l⟩
    refine ⟨B, fun g a b => ?_, u2, u3, fun ν hν p hp a b => ?_⟩
    · have := u1 (T.mg n g) a b
      change B (σ.π (T.gm n (T.mg n g)) a) (σ.π (T.gm n (T.mg n g)) b) = _ at this
      rwa [T.glMap_glInverse] at this
    · have := (l (ν.map (ge T n).symm) ((ge T n).symm.isHaarMeasure_map ν) p hp a b).comp_of_map
        (ge T n).symm.continuous.aemeasurable
      have e : ((fun h : (GeneralLinearGroup.det : k.G n →* k.Kˣ).ker => B ((T.irr σ).π h.1 a) b) ∘ (ge T n).symm) =
          fun h : (GeneralLinearGroup.det : x.G n →* x.Kˣ).ker => B (σ.π h.1 a) b := funext fun h => by
        show B (σ.π (T.gm n (T.mg n h.1)) a) b = _
        rw [T.glMap_glInverse]
      rwa [e] at this
  · rintro ⟨B, u1, u2, u3, l⟩
    refine ⟨B, fun g a b => u1 _ a b, u2, u3, fun ν hν p hp a b => ?_⟩
    exact (l (ν.map (ge T n)) ((ge T n).isHaarMeasure_map ν) p hp a b).comp_of_map (ge T n).continuous.aemeasurable

theorem ess_iff (I : IrreducibleTransport₂) (T : Tr k x) (σ : LocalCorrespondence.Irr x n) (t : ℝ) : (T.irr σ).EssSq t ↔ σ.EssSq t := by
  refine and_congr Iff.rfl ?_
  rw [(I.bij k x T n).2.exists]
  refine exists_congr fun σ₀ => ?_
  rw [(I.un k x T).2.1.2.exists]
  refine exists_congr fun χ => ?_
  refine and_congr (lp_iff T σ₀ _) (and_congr ?_ (I.tw k x T n σ₀ σ χ))
  rw [(I.un k x T).1.2.forall]
  refine forall_congr' fun z => ?_
  have e : ‖((T.un z : x.Kˣ) : x.K)‖ = k.ab z := T.ab z
  rw [e]
  rfl

theorem euler (T : Tr k x) (P : ℂ → ℂ) : LocalLanglandsLocalField.Euler k P ↔ LocalCorrespondence.Euler x P := by
  unfold LocalLanglandsLocalField.Euler LocalCorrespondence.Euler
  rw [T.q]

theorem lang (h2 : QuotientTransport) (h3 : TLp) (T : Tr k x) {j : ℕ} {d : Fin j → ℕ} (σ : ∀ i, LocalCorrespondence.Irr x (d i)) (π : LocalCorrespondence.Irr x n) :
    LocalLanglandsLocalField.IsLanglandsQuotientOverLocalField (fun i => T.irr (σ i)) (T.irr π) ↔ LocalCorrespondence.IsLanglandsQuotient₂ σ π :=
  and_congr (exists_congr fun t => and_congr Iff.rfl (forall_congr' fun i => (h3 k x T _ (σ i)).2 (t i)))
    (h2 k x T n j d σ 0 π)

theorem fac (h1 : LocalFactorTransport₂) (T : Tr k x) {D' : LocalLanglandsLocalField.MeasureData k} {D : LocalCorrespondence.Ms x} (e : D'.ψ = T.ps D.ψ) (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m)
    (P Pd ε : ℂ → ℂ) : LocalLanglandsLocalField.GenericPairLocalFactors D' (T.irr σ) (T.irr τ) P Pd ε ↔ LocalCorrespondence.GenericPairFactors D σ τ P Pd ε :=
  and_congr (euler T P) (and_congr (euler T Pd) (and_congr (h1 k x T D' D e n m σ τ P Pd ε)
    (h1 k x T D' D e m n τ σ P Pd ε)))

theorem pairFactors_transport (W : WeilDeligneTransport₂) (I : IrreducibleTransport₂) (h2 : TFa) (T : Tr k x) {ε' : LocalLanglandsLocalField.EpsilonSystem} {ε : LocalCorrespondence.EpsilonFactorFunction} {r' : LocalLanglandsLocalField.Rec} {r : LocalCorrespondence.Rec}
    (hE : T.EpsilonCompatible ε' ε) (hR : T.ReciprocityCompatible r' r) (D' : LocalLanglandsLocalField.MeasureData k) (D : LocalCorrespondence.Ms x) (e : D'.ψ = T.ps D.ψ) :
    (∀ n m (π : LocalLanglandsLocalField.Irr k n) (π' : LocalLanglandsLocalField.Irr k m) (U U' : LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep k (n * m)) Φ, (r' k n π).IsTensorProduct₂ (r' k m π') U →
      U.IsDual U' → LocalLanglandsLocalField.LF.deg Φ = -1 → LocalLanglandsLocalField.FacAll D' π π' (U.InverseLFactor Φ) (U'.InverseLFactor Φ) (U.weilDeligneEpsilon ε' Φ D'.ψ)) ↔
    ∀ n m (π : LocalCorrespondence.Irr x n) (π' : LocalCorrespondence.Irr x m) (U U' : LocalCorrespondence.WD x (n * m)) Φ, (r x n π).IsTensorProductWD (r x m π') U →
      U.IsDual U' → LocalCorrespondence.LF.deg Φ = -1 → LocalCorrespondence.FacAll D π π' (U.WeilDeligneLFactorInv Φ) (U'.WeilDeligneLFactorInv Φ) (U.eps ε Φ D.ψ) := by
  refine forall_congr' fun n => forall_congr' fun m => ?_
  rw [(I.bij k x T n).2.forall]
  refine forall_congr' fun σ => ?_
  rw [(I.bij k x T m).2.forall]
  refine forall_congr' fun τ => ?_
  rw [(W.bij k x T (n * m)).2.forall]
  refine forall_congr' fun U => ?_
  rw [(W.bij k x T (n * m)).2.forall]
  refine forall_congr' fun U' => ?_
  rw [T.θ.surjective.forall]
  refine forall_congr' fun Φ => ?_
  refine imp_congr ?_ (imp_congr (W.dual k x T _ U U') (imp_congr ?_ ?_))
  · rw [hR n σ, hR m τ]
    exact W.ten k x T _ _ _ _ _ _
  · rw [T.deg]
  · rw [W.linv k x T _ U Φ, W.linv k x T _ U' Φ, e, W.eps k x T ε' ε _ U Φ D.ψ hE]
    exact h2 k x T D' D e n m σ τ _ _ _

end PairFactorsLpTransport
open PairFactorsLpTransport

theorem lp_transport_of_irreducibleTransport (I : IrreducibleTransport₂) : TLp := fun _ _ T _ σ => ⟨lp_iff T σ, ess_iff I T σ⟩

theorem tfa (I : IrreducibleTransport₂) (h1 : LocalFactorTransport₂) (h2 : QuotientTransport) (h3 : TLp) : TFa := by
  intro k x T D' D e n m σ τ P Pd ε
  refine exists_congr fun a => exists_congr fun b => exists_congr fun d => exists_congr fun d' => ?_
  refine (fex I T d _).trans (exists_congr fun σ₁ => ?_)
  refine (fex I T d' _).trans (exists_congr fun τ₁ => ?_)
  refine exists_congr fun Q => exists_congr fun Qd => exists_congr fun f => ?_
  exact and_congr (lang h2 h3 T σ₁ σ) (and_congr (lang h2 h3 T τ₁ τ)
    (and_congr (forall_congr' fun i => forall_congr' fun j => fac h1 T e (σ₁ i) (τ₁ j) _ _ _) Iff.rfl))

theorem first_clause_transport (W : WeilDeligneTransport₂) (I : IrreducibleTransport₂) : PHa := by
  intro k x T a' a r' r hA hR
  exact and_congr (CorrespondenceClausesTransport.inj W I T hR) (and_congr (CorrespondenceClausesTransport.surj W I T hR) (and_congr (CorrespondenceClausesTransport.tw I T hA hR)
    (and_congr (CorrespondenceClausesTransport.cc I T hA hR) (CorrespondenceClausesTransport.dual W I T hR))))

theorem php (W : WeilDeligneTransport₂) (I : IrreducibleTransport₂) (h1 : TM) (h2 : TFa) : PHp := by
  intro k x T ε' ε r' r hE hR
  refine ⟨fun h D => ?_, fun h D' => ?_⟩
  · obtain ⟨D', e⟩ := (h1 k x T).1 D
    exact (pairFactors_transport W I h2 T hE hR D' D e).1 (h D')
  · obtain ⟨D, e, -⟩ := (h1 k x T).2 D'
    exact (pairFactors_transport W I h2 T hE hR D' D e).2 (h D)

end LocalFieldTransport
end
