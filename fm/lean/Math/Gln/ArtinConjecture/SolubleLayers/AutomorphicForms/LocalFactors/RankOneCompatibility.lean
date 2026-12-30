import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.TwistParameter
noncomputable section
namespace ArtinSoluble.X.D10
open Filter ArtinSoluble.Z ArtinSoluble.Z.Form ArtinSoluble.Z.Form.FC
variable {p : ℕ} [Fact p.Prime] {π : Form}

theorem exists_weil {a ε r} (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (x : WeilDeligneTheory.Pt) : ∃ i, RegularReciprocity.St.Over x.v i ∧ ∀ u, ∃ g : x.W, RegularReciprocity.St.IsWeilGroupImage i u g ∧ WeilDeligneTheory.weilReciprocityMap x g = a (LocalCorrespondence.lf x.v) u := by
  obtain ⟨⟨_, c, tp, ι, p1, p2, θ, p3, p4, p5, p6⟩, e, e'⟩ := LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf x.v) x (.refl _) ⟨fun _ => rfl, rfl⟩
  dsimp only at e
  obtain rfl := e.symm
  obtain rfl : c = .refl _ := e'
  obtain ⟨mA, -⟩ := LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r L _ ⟨_, _, tp, ι, p1, p2, θ, p3, p4, p5, p6⟩
  exact ⟨ι, p1, fun u => ⟨θ u, p3 u, Units.ext (mA u).symm⟩⟩

theorem hecke_par {η k a w V} (h : π.IsHecke η k) (A : LocalCorrespondence.IsArt a) (v : π.IsPar w V) (u) : LocalCorrespondence.LF.nrm π.x u • V.ρ u = (η.loc w (a (LocalCorrespondence.lf w) u) : ℂ) • 1 := by
  have N (x : LocalCorrespondence.LF) (u : x.W) : LocalCorrespondence.LF.nrm π.x u * (‖(a x u).val‖ : ℂ) ^ (-π.x : ℂ) = 1 := by
    rw [(A x).2.1, ← Real.rpow_intCast, ← Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _), LocalCorrespondence.LF.nrm, Complex.ofReal_natCast, ← Complex.cpow_add _ _ (q_ne x)]
    simp [mul_comm]
  rw [(h.par A v).2, smul_smul]
  exact congrArg (fun c : ℂ => c • (1 : LocalCorrespondence.Mat _)) ((congrArg _ (unit_loc ..)).trans ((mul_left_comm ..).trans ((congrArg _ (N _ u)).trans (mul_one _))))

theorem avatarLocalAgreement_holds : ArtinGalois.ZZ.AvatarLocalAgreement := fun p _ B _ α χ v _ A ne => by
  obtain ⟨η, k, h, av⟩ := A.exists_hecke
  obtain ⟨V, hV⟩ := α.exists_isPar (α.pl v)
  have ⟨a, ε, r, _, L, _⟩ := hV
  obtain ⟨i, o, H⟩ := exists_weil L (PadicHeckeCharacter.pt α.K v)
  refine ⟨fun _ => PadicHeckeCharacter.char_res A.char inf_le_right, V, i, (finCongr h.rank).trans finOneEquiv, hV, o, (h.par L.1 hV).1, fun u g m => ?_⟩
  obtain ⟨g', m', e⟩ := H u
  obtain rfl : g = g' := AlgEquiv.ext fun x => i.injective ((m x).trans (m' x).symm)
  refine ⟨v.D_eq.ge ((WeilDeligneTheory.weil.le _).2 g'.2).1, ?_⟩
  beta_reduce
  rw [hecke_par h L.1 hV, Matrix.smul_one_eq_diagonal, Matrix.diagonal_map (map_zero _), av.loc v ne g']
  exact congrArg (fun z => Matrix.diagonal fun _ => B.ι (η.loc (α.pl v) z)) e.symm

end ArtinSoluble.X.D10
