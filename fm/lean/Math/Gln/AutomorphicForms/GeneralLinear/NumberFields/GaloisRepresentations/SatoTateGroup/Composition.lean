import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.FromTransfers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.InducedTraces

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open ModelCorollaries.Statement (Rep CuspFormAnyRank Corresponds)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.SatoTateGroupIdentification
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.Twisted (UnitaryMatrixGroup₂)
open GeneralLinearForms.Link.ST (Irr)
open GeneralLinearForms.Link.SatoTateComponents (Lacunary)

namespace Glue
theorem ratios {l : Multiset ℂ} (h : HasDistinctDifferences₂ l) : ∃ ζ, Ratios (l.map (LanglandsGroupStatements.ex · ζ)) := by
  obtain ⟨ζ, inj⟩ := (s_ex.dense (Set.range fun p : l × l => (p.1 : ℂ) + p.2) _ Subtype.val_injective).nonempty
  refine ⟨ζ, ?_⟩
  simp only [Ratios, ← (l.mapEquiv (LanglandsGroupStatements.ex · ζ)).forall_congr_right, Multiset.mapEquiv_apply, ← s_ex.add_l, ne_eq, Equiv.apply_eq_iff_eq]
  exact fun i j k m n e => h i j k m n congr(($(inj (a₁ := ⟨_, (i, m), rfl⟩) (a₂ := ⟨_, (k, j), rfl⟩) e)).1)

theorem dual {d : ℕ} {s B : UnitaryMatrixGroup₂ d} {c : ℂ} (h : s.1ᵀ * B.1 * s.1 = c • B.1) : s.1.charpoly.roots = s.1.charpoly.roots.map (conj · * c) := by
  obtain ⟨V, x, e⟩ := LanglandsGroupTheory.Forms.exists_diagonal s.2
  have k : s.1ᵀ = (B * V).1 * diagonal (fun i => conj (x i) * c) * star (B * V).1 := by
    have : diagonal (fun i => conj (x i) * c) = c • star (diagonal x) := by rw [star_eq_conjTranspose, diagonal_conjTranspose, ← diagonal_smul]; congr 1; funext i; simp [mul_comm]
    calc s.1ᵀ = s.1ᵀ * B.1 * (s.1 * star s.1) * star B.1 := by rw [s.2.2, mul_one, mul_assoc, B.2.2, mul_one]
      _ = _ := by rw [← mul_assoc, h, this, e]; simp [mul_assoc]
  conv_lhs => rw [← charpoly_transpose, k, LanglandsGroupTheory.Forms.roots_conj (B * V).2.1]
  rw [e, LanglandsGroupTheory.Forms.roots_conj V.2.1, Multiset.map_map]
  rfl

variable {K : Type} [Field K] [NumberField K]
theorem simple : (∀ (f : RankTwoForms.Statement.Eigenform K) t, Simple (ST.tw (FiniteCoverTheory.Statement.satake f) t)) ∧ (AdelicTransferComparison.Transfers → ∀ (π : CuspFormAnyRank K) t, Simple (ST.tw π.params t)) := by
  obtain ⟨L, _, _, ⟨Θ⟩, h⟩ := FiniteCoverTheory.Main.setting.world
  obtain ⟨Z, N, ab⟩ := FiniteCoverTheory.Main.setting.closure Θ
  obtain ⟨ι, i⟩ := FiniteCoverTheory.Main.setting.infinite N h
  obtain ⟨Λ⟩ := (FiniteCoverTheory.Main.setting.labels h ab i K).1
  have k d (ρ : Rep Λ.group d) a t (i : Irr ρ) (c : Corresponds Λ ρ a) : Simple (ST.tw a t) := by
    simpa only [Simple, ST.CompactGroupLaw.norm_tw] using (ST.satoTateMoments_holds Λ d ρ a i c).2 1 1 (by simpa only [pow_one] using i.mean)
  refine ⟨fun f t => ((ST.st_two Λ h ab).2 f).elim fun ρ e => k _ ρ _ t e.1 e.2, fun T π t => ?_⟩
  obtain ⟨R, A, p⟩ := MainTheorems₃.parametric T (MainTheorems₃.potential T)
  exact (ModelCorollaries.Statement.Forward.exists_rep Λ (p.covers K).1 h ab π).elim fun ρ e => k _ ρ _ t e.2 e.1

theorem data (c : SatoTateComponents.AllRanks K) (π : CuspFormAnyRank K) (n : SatoTateComponents.Normal π.params) : ∃ D : SatoTateComponents.Data (fun _ : Unit => π.n) fun _ => π.params, D.Laws ∧ D.Exact :=
  c.data _ _ _ fun _ => ⟨n, .of_forall fun _ => (Multiset.card_map ..).trans (Finset.card_fin _)⟩

theorem criteria (g : Groups K) (c : SatoTateComponents.AllRanks K) (T : AdelicTransferComparison.Transfers) : Criteria K := fun π n nl h => by
  obtain ⟨D, -, ex⟩ := data c π n
  have law : ST.LawIn _ _ D.G := ⟨D.compact, D.g, D.roots, D.equidistributed₂⟩
  have nm := (g Unit _ _ D.G () law (by simpa only [Simple, ST.CompactGroupLaw.norm_tw] using simple.2 T π 0)).1
  suffices f : Full (D.G.map (Pi.evalMonoidHom _ ())) from @ST.st_haar _ _ _ K _ _ _ D.G (fun _ => π.pos) law fun s e => by
    obtain ⟨x, m, q⟩ := f _ (e ())
    exact (show x = s from funext fun _ => q) ▸ m
  obtain ⟨Y, v, b, hY, sat, r⟩ | ⟨l, τ, hl, r⟩ | ⟨three, fr⟩ := h
  · obtain ⟨x, m, q⟩ := (ex.unram v (fun _ => b) fun _ => ⟨Y, hY, sat⟩).2
    exact nm.one nl ⟨_, ⟨x, m, rfl⟩, (congrArg Ratios (congrFun q ())).mpr r⟩
  · obtain ⟨u, q, -⟩ := ex.hodge (fun _ => l) fun _ => hl
    obtain ⟨ζ, r⟩ := ratios r
    exact nm.one nl ⟨_, ⟨_, (u τ (.ofAdd ζ)).2, rfl⟩, (congrArg Ratios (q τ ζ ())).mpr r⟩
  · refine (nm.three three nl).resolve_right fun ⟨B, _, _, k⟩ => ?_
    obtain ⟨v, ne, q⟩ := (fr.and_eventually D.roots).exists
    obtain ⟨z, k⟩ := k _ ⟨_, (D.g v).2, rfl⟩
    exact ne z (q () ▸ dual k)

theorem levelOne (l : SatoTateComponents.LevelOne) (c : SatoTateComponents.AllRanks ℚ) (π : CuspFormAnyRank ℚ) (n : SatoTateComponents.Normal π.params) (e : π.form.S = ∅) : ¬Lacunary π.params := by
  obtain ⟨D, laws, ex⟩ := data c π n
  obtain ⟨f, hf⟩ := (s_eig ℚ).2 π.n π.pos (ofReleaseK π.form)
  have sat v : (⟨1, fun _ => f, 0⟩ : RealIsobaricSum ℚ).HasIsobaricSatakeParameters v (π.params v) := ⟨fun _ => π.params v, fun _ => hf v (show v ∉ π.form.S by simp [e]), by simp⟩
  have := l _ _ _ D ex fun v _ => ⟨_, _, ⟨fun _ => rfl, .of_forall sat⟩, sat v⟩
  have one x : D.κ x = 1 := (D.ker x).2 (show x ∈ connectedComponent 1 by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  have k := laws.level (.X ((), 1))
  rw [Nat.card_eq_zero.2 (.inl ⟨fun ⟨s, h⟩ => by
    obtain ⟨y, rfl⟩ := D.onto s
    have := h 1 ((one _).trans (one _).symm)
    simp only [SatoTateComponents.ev, SatoTateComponents.spec, MvPolynomial.eval_X, zpow_one, Multiset.map_id', ← trace_eq_sum_roots_charpoly] at this
    simp [π.pos.ne'] at this⟩)] at k
  exact not_not.2 (by simpa [SatoTateComponents.ev] using k)
end Glue
open Glue

theorem end_of (g : ∀ (K : Type) [Field K] [NumberField K], Groups K) (c : SatoTateComponents.End) : End :=
  ⟨fun K _ _ => ⟨g K, simple.1⟩, fun K _ _ T => ⟨criteria (g K) ((c.2 K).2 T) T, simple.2 T⟩, fun T => levelOne c.1 ((c.2 ℚ).2 T)⟩

end GeneralLinearForms.Link.SatoTateGroupIdentification
