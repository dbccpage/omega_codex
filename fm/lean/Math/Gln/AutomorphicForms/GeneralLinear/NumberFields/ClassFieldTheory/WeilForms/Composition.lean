import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Lemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.ChebotarevFiniteImages

open NumberField Filter RamanujanSelberg Topology
open GaussianFoundations.Motives (Qbar GalQ)

namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted Pre

theorem glue (l3 : St_artin) (l4 : St_local) (l5 : WeilFormArtinLaw) (l6 : St_quot) (l10 : St_limit) (l12 : St_infty) (l14 : St_lifts) (l15 : St_artinWeil) (l16 : St_unbounded) : JoinWeil := fun t => by
  have pot := MainTheorems₃.potential t
  obtain ⟨M, P, x⟩ := Cuspidal.s_extra t
  obtain ⟨G⟩ := MainTheorems₃.frame t pot
  have h := liftingCondition M
  have fu : Functorial M.fam := functorial_of wreathRulesAndCycleRepresentatives_holds s_dec s_par s_cls s_sat Twisted.s_fac Twisted.s_inf G M
  have n := s_nat s_weil M P h
  obtain ⟨A, g, a⟩ := s_arch s_shifts (fun K _ _ => ((Descent.conclusionsOfTransfersAndPotential₂ t pot).2.2.2 K).2.2.2.1) M P h n
  obtain ⟨F₀, θ₀, T₀, B₀⟩ := l3 M P x
  have o := l5 M P F₀ θ₀ x (tensorInductionOfFunctorial_holds wreathRulesAndCycleRepresentatives_holds (tensorPower_ten_holds wreathRulesAndCycleRepresentatives_holds) s_cyc M.fam fu) T₀ B₀
  refine ⟨l6 F₀ o, fun F F' w w' => ?_, M.fam, A, h.isRec, a, fun F w => ?_⟩
  · obtain ⟨θ, s, p, k⟩ := l10 F F' w.1 w'
    have i : Function.Injective θ := (injective_iff_map_eq_one θ).2 fun z e => w.2 z fun E _ _ i =>
      have m : z ∈ F.H i := mem_H.2 fun x => by rw [← k.1, e, map_one]; rfl
      ⟨m, by rw [← k.2 E i z m, e, (w'.1.1.2 E i).one]⟩
    let e := MulEquiv.ofBijective θ ⟨i, s⟩
    exact ⟨⟨e, θ.continuous, (e.toEquiv.toHomeomorphOfContinuousClosed θ.continuous p.isClosedMap).continuous_invFun⟩, k⟩
  obtain ⟨θ₁, s, -, k⟩ := l10 F₀ F o w
  have T : Tied M F (θ₁.comp θ₀) := ⟨s.comp T₀.onto, fun z => (k.1 _).trans (T₀.gal z), fun z => (congrArg GaussianFoundations.Ideles.pos (k.2 ℚ _ _ (mem_H_rat _ _))).trans (T₀.pos z),
    fun E _ _ χ ξ t u => by rw [← T₀.char E χ ξ t u, ← k.2 E _ _ (T₀.mem.2 u.2)]; rfl⟩
  generalize θ₁.comp θ₀ = θ at T
  have cj {Γ : Type} [Group Γ] [TopologicalSpace Γ] (j : Γ →ₜ* M.Z) (y : M.Z) : ∃ l : Γ →ₜ* F.W, ∀ g, l g = θ (y⁻¹ * j g * y) :=
    ⟨⟨MonoidHom.mk' (fun g => θ (y⁻¹ * j g * y)) fun a b => by simp [mul_assoc], by show Continuous fun g => θ (y⁻¹ * j g * y); fun_prop⟩, fun _ => rfl⟩
  have li := l14 M P A F θ x n g T w
  refine ⟨⟨fun e => ?_, fun p e => ?_⟩, fun K _ _ => ⟨fun i => l15 F M.fam A K i fun D => li K K D i, fun N _ _ _ _ D i => ⟨li K N D i, l16 M F θ M.fam A T w K N D i (li K N D i)⟩⟩⟩
  · obtain ⟨y, -, m⟩ := l12 M P A F θ n g T w.1.1 e
    obtain ⟨l, el⟩ := cj P.ι y
    exact ⟨l, fun g => el g ▸ m g⟩
  · obtain ⟨y, hy⟩ := ((h.rules ℚ).2.2.2 p).1.all e
    obtain ⟨m, c⟩ := l4 M F θ T w.1.1 p e y hy
    obtain ⟨l, el⟩ := cj (M.j p) y
    refine ⟨l, fun g => ?_⟩
    rw [el]
    refine ⟨m g, fun d hd E _ _ i v hi hv => (c E i v d _ hv).1 ⟨g, ?_, hd, rfl⟩⟩
    simp only [CompletionLanglandsSubgroup, Subgroup.mem_comap, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
    exact fun z => ((m g).1 _).symm.trans (congrArg e (mem_H.1 hi z))

end GeneralLinearForms.WeilForms
