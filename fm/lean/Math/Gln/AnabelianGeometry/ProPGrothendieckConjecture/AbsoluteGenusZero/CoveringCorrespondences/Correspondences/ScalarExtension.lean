import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.Correspondences.LinearFormOfValues

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Module Filter Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb chi)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {k : IntermediateField ℚ_[p] (Qb p)} {u y : F} {π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p} {d : GaloisGroupOverLine k u} {m : ℕ}
  {V : Type} [AddCommGroup V] [Module ℚ_[p] V] {ι : V →ₗ[ℚ_[p]] Ge (Qb p)⟮u, y⟯ → ℚ_[p]} {g : GaloisGroupOverLine k u →* End ℚ_[p] V} {H : Type} [AddCommGroup H] [Module ℂ_[p] H] {η : GaloisGroupOverLine k u →* End ℂ_[p] H}
attribute [local instance] cpDistribMulAction cpMulAction cpModuleAddMonoid cpModuleAddZeroClass cpDistribSMul qpDistribMulAction qpMulAction
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000 in
theorem j1_P [IsAlgClosed F] (v1 : V1) (cc : IsCyclicCoveringOfLine y π d m) (nw : IsNewPartAction d m ι g) {θ : ℂ_[p]} {τ : GaloisGroupOverLine k u → End ℂ_[p] (CurveHomProduct p fun _ : Fin 1 => (Qb p)⟮u, y⟯)} {j : H →ₗ[ℂ_[p]] CurveHomProduct p fun _ : Fin 1 => (Qb p)⟮u, y⟯}
    (ji : Function.Injective j) (jr : j.range = (τ d).eigenspace θ) (hθ : IsPrimitiveRoot θ (p ^ (m + 1)))
    (sy : ∀ γ, IsCurvePermutingAction (fun _ : Fin 1 => (Qb p)⟮u, y⟯) (π γ) 1 (fun _ => γ.toRingEquiv) (τ γ) ∧ ∀ l, j (η γ l) = τ γ (j l)) :
    ∃ (P : V →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H) (J : H →ₗ[ℂ_[p]] Ge (Qb p)⟮u, y⟯ → ℂ_[p]), (∀ h, J h = (j h 0).1) ∧ Function.Injective J ∧ (∀ (γ : GaloisGroupOverLine k u) h, CarriesFunctionTo γ (J h) (J (η γ h))) ∧
      (∀ v, J (P v) = fun x => ∑ i ∈ Finset.range (p ^ (m + 1)), ι (g (d ^ i) v) x • θ⁻¹ ^ i) ∧ Submodule.span ℂ_[p] (Set.range P) = ⊤ ∧ ∀ γ v, P (g γ v) = η γ (P v) := by
  obtain ⟨J, hJ⟩ : ∃ J : H →ₗ[ℂ_[p]] Ge (Qb p)⟮u, y⟯ → ℂ_[p], ∀ h, J h = (j h 0).1 := ⟨Submodule.subtype _ ∘ₗ LinearMap.proj 0 ∘ₗ j, fun _ => rfl⟩
  have Ji : Function.Injective J := fun a b e => ji (funext fun i => Subtype.ext (by rwa [Subsingleton.elim i 0, ← hJ, ← hJ]))
  have pr := fun (γ : GaloisGroupOverLine k u) z => (((sy γ).1 0).2.1 z).2
  have mv : ∀ (γ : GaloisGroupOverLine k u) h, CarriesFunctionTo γ (J h) (J (η γ h)) := fun γ h a b o => by rw [hJ, hJ, (sy γ).2]; exact ((sy γ).1 0).2.2 _ a b o
  obtain ⟨-, -, cm, hv⟩ := v1 p F k u y π d m V ι g cc nw
  refine (hv θ hθ J.range _ (fun l => ⟨?_, fun ⟨a, b⟩ => ?_⟩) fun _ _ => rfl).elim fun sp _ => ?_
  · rintro ⟨h, rfl⟩
    refine ⟨hJ h ▸ hc_mem.1 (j h 0).2, ?_⟩
    rw [← map_smul, ← ji (((sy d).2 h).trans ((End.mem_eigenspace_iff.1 (jr ▸ ⟨h, rfl⟩)).trans (map_smul j θ h).symm))]
    exact mv d h
  · obtain ⟨h, e⟩ : (fun _ => ⟨l, Submodule.subset_span a⟩) ∈ j.range := jr ▸ End.mem_eigenspace_iff.2 (funext fun i => Subtype.ext (j1_mv d.toRingEquiv (pr d) (((sy d).1 i).2.2 _) b))
    exact ⟨h, by rw [hJ, e]⟩
  choose P hP using fun v => sp.ge (Submodule.subset_span ⟨v, rfl⟩)
  refine ⟨⟨⟨P, fun a b => Ji ?_⟩, fun c a => Ji ?_⟩, J, hJ, Ji, mv, hP, Submodule.map_injective_of_injective Ji ?_, fun γ v => Ji (j1_mv γ.toRingEquiv (pr γ) (fun a b o => ?_) (mv γ _))⟩
  · rw [map_add, hP, hP, hP]; funext; simp [add_smul, Finset.sum_add_distrib]
  · show J (P (c • a)) = J (_ • P a)
    rw [J.map_smul, hP a, hP (c • a), algebraMap_smul]; funext; simp [Finset.smul_sum, mul_smul]
  · rw [Submodule.map_span, Submodule.map_top, ← Set.range_comp, sp]
    exact congrArg _ (congrArg _ (funext hP))
  · show J (P _) _ = J (P _) _
    rw [hP, hP]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← nw.2.1 γ (g (d ^ i) v) a b o, map_pow, ← End.mul_apply, ← ((cm γ).pow_right i).eq, End.mul_apply]
theorem j1_T (rb : CompleteCurveMapsFreeValues) (ge : GermsNatural) {Ω' : Type} [Field Ω'] [Algebra (Qb p) Ω'] [IsAlgClosed Ω'] {r : ℕ} {C : Fin r → IntermediateField (Qb p) Ω'} (cv : ∀ i, Cv (C i) ∅) (ii : Function.Injective ι)
    {P : V → H} {J : H →ₗ[ℂ_[p]] Ge (Qb p)⟮u, y⟯ → ℂ_[p]} {s : Finset ℕ} {D : ℕ → V → V} {c : ℕ → ℂ_[p]} (hP : ∀ v, J (P v) = fun x => ∑ i ∈ s, ι (D i v) x • c i)
    (sp : Submodule.span ℂ_[p] (Set.range P) = ⊤) {ψ : V →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (Qb p) Ω'} (hψ : ∀ v i, ψ v i ∈ GermSpanOfClasses p (C i)) :
    ∃ T : H →ₗ[ℂ_[p]] CurveHomProduct p C, ∀ h (f : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]), ∃ v, ι v = f ∘ J h ∧ linearFormGerms C f (T h) = ψ v := by
  let R := fun h w => ∀ f : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p], ∃ v, ι v = f ∘ J h ∧ linearFormGerms C f w = ψ v
  have ad : ∀ h w h' w', R h w → R h' w' → R (h + h') (w + w') := fun h w h' w' a b f => by
    obtain ⟨v, a, a'⟩ := a f
    obtain ⟨v', b, b'⟩ := b f
    exact ⟨v + v', by rw [map_add, map_add, a, b]; exact funext fun _ => (f.map_add _ _).symm, by rw [map_add, map_add, a', b']⟩
  have sm : ∀ (c : ℂ_[p]) h w, R h w → R (c • h) (c • w) := fun c h w a f => by
    rw [map_smul]
    exact a (f ∘ₗ LinearMap.mulLeft _ c)
  have un : ∀ h w w', R h w → R h w' → w = w' := fun h w w' a b => eq_of_linearFormGerms_eq rb ge cv fun f => by
    obtain ⟨v, a, a'⟩ := a f
    obtain ⟨v', b, b'⟩ := b f
    rw [a', b', ii (a.trans b.symm)]
  choose κ hκ using fun v => exists_linearFormGerms_eq_smul cv (hψ v)
  have ex : ∀ h ∈ Submodule.span ℂ_[p] (Set.range P), ∃ w, R h w := fun h m => by
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨v, rfl⟩ := m
      refine ⟨∑ i ∈ s, c i • κ (D i v), fun f => ⟨∑ i ∈ s, f (c i) • D i v, funext fun x => by simp [hP, mul_comm], ?_⟩⟩
      simp only [map_sum, linearFormGerms_smul, hκ, map_smul]
      simp
    | zero => exact ⟨0, fun f => ⟨0, by rw [map_zero, map_zero]; exact funext fun _ => f.map_zero.symm, by rw [map_zero, map_zero]⟩⟩
    | add _ _ _ _ a b => exact a.elim fun _ a => b.elim fun _ b => ⟨_, ad _ _ _ _ a b⟩
    | smul c _ _ a => exact a.elim fun _ a => ⟨_, sm c _ _ a⟩
  choose T hT using fun h => ex h (sp ▸ trivial)
  exact ⟨⟨⟨T, fun a b => un _ _ _ (hT _) (ad _ _ _ _ (hT a) (hT b))⟩, fun c a => un _ _ _ (hT _) (sm c _ _ (hT a))⟩, hT⟩
theorem j1_in {C : IntermediateField (Qb p) F} {a : RingAut F} {l l' : Ge C → ℂ_[p]} (h : ∀ x y, l' (x * y) = l' x + l' y) (w : Ge C) (e : CarriesFunctionTo a l l') : CarriesFunctionTo ((liftTrivialOnConstants w).1.1 * a) l l' := fun x v o => by
  rw [← e x (w⁻¹ * v * w) fun z => w.1.symm_apply_eq.2 (o z)]
  refine add_left_cancel (a := l' w) ?_
  rw [← h w (_ * _), add_comm, ← h]
  congr 1
  group
end ProPGrothendieck.AbsoluteGenusZero.N
