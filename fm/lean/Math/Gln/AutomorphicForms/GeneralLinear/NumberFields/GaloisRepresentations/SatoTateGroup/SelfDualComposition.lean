import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.SelfDualSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.Composition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.Main

open NumberField Filter RamanujanSelberg Matrix
open ModelCorollaries.Statement (HasMean CuspFormAnyRank Rep)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.SatoTateGroupIdentification
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.Twisted (UnitaryMatrixGroup₂)
open GeneralLinearForms.Link.ST (UnitaryGroupProduct₂ LawIn)
open GeneralLinearForms.Link.SatoTateComponents (Lacunary)

namespace DualGlue
theorem ratios {l : Multiset ℂ} (h : DistinctSumsExceptZero l) : ∃ ζ, DistinctProductsExcept 1 (l.map (LanglandsGroupStatements.ex · ζ)) := by
  obtain ⟨ζ, inj⟩ := (s_ex.dense (Set.range fun p : l × l => (p.1 : ℂ) + p.2) _ Subtype.val_injective).nonempty
  refine ⟨ζ, h.1.map_on fun x hx y hy e => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i : l, i = x := ⟨⟨x, 0, Multiset.count_pos.2 hx⟩, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ i : l, i = y := ⟨⟨y, 0, Multiset.count_pos.2 hy⟩, rfl⟩
    exact add_left_cancel congr(($(inj (a₁ := ⟨_, (i, i), rfl⟩) (a₂ := ⟨_, (i, j), rfl⟩) (by simp only [s_ex.add_l, e]))).1)
  simp only [← (l.mapEquiv (LanglandsGroupStatements.ex · ζ)).forall_congr_right, Multiset.mapEquiv_apply, ← s_ex.add_l, ne_eq, Equiv.apply_eq_iff_eq]
  exact fun i j k m n e => (h.2 i j k m n congr(($(inj (a₁ := ⟨_, (i, m), rfl⟩) (a₂ := ⟨_, (k, j), rfl⟩) e)).1)).imp_right fun z => by simp [z, LanglandsGroupStatements.ex]

variable {K : Type} [Field K] [NumberField K]
theorem normal (T : AdelicTransferComparison.Transfers) (π : CuspFormAnyRank K) (s : ∀ᶠ v in cofinite, π.params v = (π.params v).map conj) : SatoTateComponents.Normal π.params := by
  obtain ⟨L, _, _, ⟨Θ⟩, h⟩ := FiniteCoverTheory.Main.setting.world
  obtain ⟨Z, N, ab⟩ := FiniteCoverTheory.Main.setting.closure Θ
  obtain ⟨ι, i⟩ := FiniteCoverTheory.Main.setting.infinite N h
  obtain ⟨Λ⟩ := (FiniteCoverTheory.Main.setting.labels h ab i K).1
  obtain ⟨R, A, p⟩ := MainTheorems₃.parametric T (MainTheorems₃.potential T)
  obtain ⟨ρ, c, -⟩ := ModelCorollaries.Statement.Forward.exists_rep Λ (p.covers K).1 h ab π
  refine .inl ⟨π, .rfl, .inr ⟨2, two_pos, ?_⟩⟩
  filter_upwards [s, c] with v s ⟨⟨u, f⟩, r⟩
  have k := congr(($s).prod)
  rw [← map_multiset_prod] at k
  rw [sq]
  nth_rw 1 [k]
  rw [← r u f, ← det_eq_prod_roots_charpoly]
  exact (det_of_mem_unitary (ρ u).2).1
end DualGlue
open DualGlue

theorem dual_of (d : St_dual) (l : SatoTateComponents.ForLie fun Γ _ _ _ => St_lie Γ) (g : St_gen) (e : End) (K : Type) [Field K] [NumberField K] : EndDual K := by
  have G (J : Type) [Fintype J] (n : J → ℕ) (α : J → Sys K) (G : Subgroup (UnitaryGroupProduct₂ n)) (i : J) (B : UnitaryMatrixGroup₂ (n i)) (ε : ℂ) (law : LawIn n α G) (s : Simple (α i)) (nl : ¬Lacunary (α i))
      (he : ε = 1 ∨ ε = -1) (hB : B.1ᵀ = ε • B.1) (k : ∀ x ∈ G, ∃ c : ℂ, (x i).1ᵀ * B.1 * (x i).1 = c • B.1)
      (o : ∃ x ∈ G, ∃ c : ℂ, (x i).1ᵀ * B.1 * (x i).1 = c • B.1 ∧ DistinctProductsExcept c (SatoTateComponents.spec x i)) : Holds (G.map (Pi.evalMonoidHom _ i)) B ε := by
    have irr := ((e.groups K).1 J n α G i law s).1.irr
    obtain ⟨_, γ, r, eq⟩ := law
    obtain ⟨x, m, c, hc, o⟩ := o
    let τ : Rep G (n i) := ⟨(Pi.evalMonoidHom _ i).comp G.subtype, (continuous_apply i).comp continuous_subtype_val⟩
    have iτ : ST.Irr τ := SatoTateComponents.Glue.irr_mono irr fun ⟨_, y, m, q⟩ => ⟨⟨y, m⟩, congrArg Subtype.val q⟩
    obtain ⟨W, -, kp, ex, pr, -, form⟩ := l G _ τ iτ
    refine (g _ W _ fun X hX a b => (ex X hX a b).imp fun _ ⟨⟨y, q⟩, z⟩ => ⟨⟨y, y.2, q⟩, z⟩).2 B ε he hB (d _ W B (x i) ε c
      (pr ((SatoTateComponents.lacunary_iff_not_lieIrreducible K G γ _ τ _ eq iτ (r.mono fun _ k => k i)).2 nl)) he hB (form _ fun y => ?_) (kp ⟨x, m⟩) hc o)
    exact Submodule.mem_span_singleton.2 ((k _ y.2).imp fun _ => Eq.symm)
  refine ⟨G, fun T π s nl h => ?_⟩
  obtain ⟨D, -, ex⟩ := Glue.data ((SatoTateComponents.final.2 K).2 T) π (normal T π s)
  have law : LawIn _ _ D.G := ⟨D.compact, D.g, D.roots, D.equidistributed₂⟩
  have si : Simple π.params := by simpa only [Simple, ST.CompactGroupLaw.norm_tw] using (e.ranks K T).2 π 0
  obtain ⟨B, ε, he, hB, k, m, -⟩ := ((e.groups K).1 Unit _ _ D.G () law si).2 0 (s.mono fun v s => by
    simpa [map_multiset_sum] using congr(($s).sum))
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, div_one] at k m
  refine ⟨_, B, ε, law, he, hB, m, by simpa only [one_smul] using k, G Unit _ _ D.G () B ε law si nl he hB (fun x m => ⟨_, k x m⟩) ?_⟩
  obtain ⟨Y, v, b, hY, sat, r⟩ | ⟨l, τ, hl, r⟩ := h
  · obtain ⟨x, m, q⟩ := (ex.unram v (fun _ => b) fun _ => ⟨Y, hY, sat⟩).2
    exact ⟨x, m, 1, k x m, (congrArg (DistinctProductsExcept 1) (congrFun q ())).mpr r⟩
  · obtain ⟨u, q, -⟩ := ex.hodge (fun _ => l) fun _ => hl
    obtain ⟨ζ, r⟩ := ratios r
    exact ⟨_, (u τ (.ofAdd ζ)).2, 1, k _ (u τ _).2, (congrArg (DistinctProductsExcept 1) (q τ ζ ())).mpr r⟩

end GeneralLinearForms.Link.SatoTateGroupIdentification
