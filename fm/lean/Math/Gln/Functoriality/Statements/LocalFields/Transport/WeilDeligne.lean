import Gln.Functoriality.Statements.LocalFields.Transport.Defs
open Matrix
noncomputable section
namespace LocalFieldTransport
namespace WeilDeligneFieldIsoTransport
variable {k : LocalLanglandsLocalField.LF} {x : LocalCorrespondence.LF} {l m n : ℕ} (T : Tr k x)

theorem fa {p : k.W → Prop} {r : x.W → Prop} (h : ∀ w, p w ↔ r (T.θ w)) : (∀ w, p w) ↔ ∀ w, r w :=
  (forall_congr' h).trans T.θ.surjective.forall.symm

def dw (V : LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep k n) : LocalCorrespondence.WD x n where
  ρ := V.ρ.comp T.θ.symm.toMonoidHom
  N := V.N
  smooth := V.smooth.preimage T.t2
  nil := V.nil
  rel w := by
    have h := V.rel (T.θ.symm w)
    rw [← T.nrm, T.θ.apply_symm_apply] at h
    exact h
  ss w := V.ss (T.θ.symm w)

theorem weilDeligneTransport_rightInverse (V : LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep k n) : T.wd (dw T V) = V := by
  have h : (T.wd (dw T V)).ρ = V.ρ := MonoidHom.ext fun w => by
    show V.ρ (T.θ.symm (T.θ w)) = V.ρ w
    rw [T.θ.symm_apply_apply]
  cases V with
  | mk ρ N smooth nil rel ss =>
    simp only [Tr.wd, dw, LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep.mk.injEq]
    exact ⟨h, trivial⟩

theorem wd_inj : Function.Injective (T.wd : LocalCorrespondence.WD x n → LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep k n) := by
  intro V U h
  have h1 : V.ρ = U.ρ := MonoidHom.ext fun w => by
    obtain ⟨w, rfl⟩ := T.θ.surjective w
    exact congrArg (fun A : LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep k n => A.ρ w) h
  have h2 : V.N = U.N := congrArg (fun A : LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep k n => A.N) h
  cases V
  cases U
  simp only [LocalCorrespondence.WD.mk.injEq]
  exact ⟨h1, h2⟩

theorem bij (n : ℕ) : Function.Bijective (T.wd : LocalCorrespondence.WD x n → LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep k n) :=
  ⟨wd_inj T, fun V => ⟨dw T V, weilDeligneTransport_rightInverse T V⟩⟩

theorem tr (V : LocalCorrespondence.WD x n) : (T.wd V).tr = fun w => V.tr (T.θ w) := rfl

theorem irr (V : LocalCorrespondence.WD x n) : (T.wd V).Irr ↔ V.Irr :=
  and_congr_right fun _ => forall_congr' fun _ => imp_congr (fa T fun _ => Iff.rfl) Iff.rfl

theorem sum {ι : Type} [Fintype ι] (d : ι → ℕ) (V : ∀ i, LocalCorrespondence.WD x (d i)) (s : ι → ℂ) (U : LocalCorrespondence.WD x n) :
    LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep.IsSum (fun i => T.wd (V i)) s (T.wd U) ↔ LocalCorrespondence.WD.IsSum V s U :=
  and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ => forall_congr' fun _ =>
    and_congr_right fun _ => fa T fun w => by rw [T.nrm]; exact Iff.rfl

theorem iso (V U : LocalCorrespondence.WD x n) : (T.wd V).Iso (T.wd U) ↔ V.Iso U :=
  exists_congr fun _ => and_congr_right fun _ => fa T fun _ => Iff.rfl

theorem isTensor_iff (V : LocalCorrespondence.WD x n) (V' : LocalCorrespondence.WD x m) (U : LocalCorrespondence.WD x l) :
    (T.wd V).IsTensorProduct₂ (T.wd V') (T.wd U) ↔ V.IsTensorProductWD V' U :=
  and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => and_congr_right fun _ => fa T fun _ => Iff.rfl

theorem dual (V U : LocalCorrespondence.WD x n) : (T.wd V).IsDual (T.wd U) ↔ V.IsDual U :=
  exists_congr fun _ => and_congr_right fun _ => fa T fun _ => Iff.rfl

theorem sp (j : ℕ) (V : LocalCorrespondence.WD x m) (U : LocalCorrespondence.WD x n) : (T.wd V).IsTensorSpecial j (T.wd U) ↔ V.IsSpecialTwist j U :=
  and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ =>
    fa T fun w => by rw [T.nrm]; exact Iff.rfl

theorem ess (U : LocalCorrespondence.WD x n) (t : ℝ) : (T.wd U).IsEssSquareIntegrableParameter t ↔ U.IsEssentiallyDiscreteParameter t := by
  refine and_congr ⟨?_, ?_⟩ (fa T fun w => by rw [T.nrm]; exact Iff.rfl)
  · rintro ⟨m, j, V, hV, hs⟩
    obtain ⟨V, rfl⟩ := (bij T m).2 V
    exact ⟨m, j, V, (irr T V).1 hV, (sp T j V U).1 hs⟩
  · rintro ⟨m, j, V, hV, hs⟩
    exact ⟨m, j, T.wd V, (irr T V).2 hV, (sp T j V U).2 hs⟩

theorem inv (V : LocalCorrespondence.WD x n) : (T.wd V).inv = V.inv := by
  ext a
  simp only [LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep.inv, LocalCorrespondence.WD.inv, Submodule.mem_iInf]
  exact fa T fun w => by rw [T.deg]; exact Iff.rfl

theorem invN (V : LocalCorrespondence.WD x n) : (T.wd V).inertiaInvariantsKerMonodromy₂ = V.inertiaInvariantsKerMonodromy := by
  simp only [LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep.inertiaInvariantsKerMonodromy₂, LocalCorrespondence.WD.inertiaInvariantsKerMonodromy, inv]
  rfl

theorem linv (V : LocalCorrespondence.WD x n) (Φ : k.W) : (T.wd V).InverseLFactor Φ = V.WeilDeligneLFactorInv (T.θ Φ) := by
  funext s
  simp only [LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep.InverseLFactor, LocalCorrespondence.WD.WeilDeligneLFactorInv, invN, T.q]
  rfl

theorem eps (ε' : LocalLanglandsLocalField.EpsilonSystem) (ε : LocalCorrespondence.EpsilonFactorFunction) (V : LocalCorrespondence.WD x n) (Φ : k.W) (ψ : AddChar x.K Circle) (h : T.EpsilonCompatible ε' ε) :
    (T.wd V).weilDeligneEpsilon ε' Φ (T.ps ψ) = V.eps ε (T.θ Φ) ψ := by
  funext s
  have h1 : (T.wd V).tr * LocalLanglandsLocalField.LF.weilNormComplexPow s = fun w => (V.tr * LocalCorrespondence.LF.nrm s : x.W → ℂ) (T.θ w) := by
    funext w
    simp only [Pi.mul_apply, T.nrm]
    rfl
  have h2 := h ψ (V.tr * LocalCorrespondence.LF.nrm s)
  rw [← h1] at h2
  simp only [LocalLanglandsLocalField.FrobeniusSemisimpleWeilDeligneRep.weilDeligneEpsilon, LocalCorrespondence.WD.eps, inv, invN, T.q, h2]
  rfl

end WeilDeligneFieldIsoTransport

theorem tw : WeilDeligneTransport₂ where
  bij _ _ T n := WeilDeligneFieldIsoTransport.bij T n
  tr _ _ T _ V := WeilDeligneFieldIsoTransport.tr T V
  irr _ _ T _ V := WeilDeligneFieldIsoTransport.irr T V
  sum _ _ T _ _ d V s _ U := WeilDeligneFieldIsoTransport.sum T d V s U
  iso _ _ T _ V U := WeilDeligneFieldIsoTransport.iso T V U
  ten _ _ T _ _ _ V V' U := WeilDeligneFieldIsoTransport.isTensor_iff T V V' U
  dual _ _ T _ V U := WeilDeligneFieldIsoTransport.dual T V U
  sp _ _ T j _ _ V U := WeilDeligneFieldIsoTransport.sp T j V U
  ess _ _ T _ U t := WeilDeligneFieldIsoTransport.ess T U t
  linv _ _ T _ V Φ := WeilDeligneFieldIsoTransport.linv T V Φ
  eps _ _ T ε' ε _ V Φ ψ h := WeilDeligneFieldIsoTransport.eps T ε' ε V Φ ψ h

end LocalFieldTransport
end
