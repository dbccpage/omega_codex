import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Uniqueness.DatumExistence

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}

theorem exists_kummerCocycle_parameter_ratio (hK : KummerCocycleProperties p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : G.Good p x g)
    (hN : Nodes π x G.c) (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h) (h1 : E1 G = ⊤) {v : Fin (G.r + 1)} {b : FlagAtVertex G v}
    {s s' : (C v).M} (hs : (C v).Par b s) (hs' : (C v).Par b s') : ∃ (u : Qb p) (κ : Γ → ℤ_[p]),
      IsPadicKummerCocycle ε u κ ∧ ((C v).b b).1.valuation (s' / s - algebraMap (Qb p) (C v).M u) < 1 := by
  refine (ClassGroupPTorsion.C.exists_value_thm ((C v).b b) (g := s' / s)
    ((((C v).b b).1.valuation_le_one_iff _).1 (valuation_uniformizer_div_eq_one hs.1 hs'.1).le)).elim fun u hu => ?_
  refine (exists_compatible_p_power_roots u).elim fun ρ hρ => ?_
  have K := kummer_cocycle_at_flag hK hS hp hH hG hN hε hC b
  refine K.2.1.exists.elim fun O o => ?_
  have K1 := (K.2.2 O o).1
  have K2 := (K.2.2 O o).2
  refine (K2 s hs).1.elim fun κ c => (K2 s' hs').1.elim fun κ' c' => ?_
  refine (((K2 s hs).2 κ c).2.2.2 s' κ' ρ hs' c' (by rw [hρ.1]; exact hu) hρ.2).elim fun a ha => ?_
  have m := as_StEv hS hp hH hG hN b
  refine (Classical.axiomOfChoice (flag_stabilizer_surjects hS hp hH hG hN h1 b.1)).elim fun t ht => ?_
  refine ⟨u, fun σ => κ' ⟨_, m (ht σ).1⟩ - κ ⟨_, m (ht σ).1⟩ - (chE π (t σ) - 1) * a,
    ⟨ρ, hρ.1, hρ.2, fun σ l => ?_⟩, hu⟩
  exact (congrArg (fun z : Γ => (z : padicAbsGaloisGroup p) (ρ l)) (ht σ).2.symm).trans
    (ha ⟨_, m (ht σ).1⟩ ((K1 _).2 (ht σ).1) l)

theorem uniformizer_ratio_residue_ne_zero {M : Type} [Field M] [Algebra (Qb p) M] {V : Place (Qb p) M} {s s' : M} (hs : IsUnif V s)
    (hs' : IsUnif V s') {u : Qb p} (hu : V.1.valuation (s' / s - algebraMap (Qb p) M u) < 1) : u ≠ 0 := by
  rintro rfl
  rw [map_zero, sub_zero] at hu
  exact hu.ne (valuation_uniformizer_div_eq_one hs hs')

theorem kummerCocycle_sub_parameter_change (hK : KummerCocycleProperties p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : G.Good p x g)
    (hN : Nodes π x G.c) (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h) {v : Fin (G.r + 1)} {b : FlagAtVertex G v}
    {s s' : (C v).M} (hs : (C v).Par b s) (hs' : (C v).Par b s') {O O' : ValuationSubring (Fx (C v).π)}
    (o : (C v).IsPlaceWithCyclicStabiliser (inc G v) b (yAt G v b) O) (o' : (C v).IsPlaceWithCyclicStabiliser (inc G v) b (yAt G v b) O') {κ κ' : VertexStabiliser₂ G v → ℤ_[p]}
    (c : (C v).Kap ε O s κ) (c' : (C v).Kap ε O' s' κ') {u : Qb p} {l : Γ → ℤ_[p]} (hl : IsPadicKummerCocycle ε u l)
    (hu : ((C v).b b).1.valuation (s' / s - algebraMap (Qb p) (C v).M u) < 1) :
    ∃ a : ℤ_[p], ∀ e : VertexStabiliser₂ G v, (e : E) ∈ St G b.1 → κ' e - κ e - (chE π e - 1) * a = l (π e) := by
  have h0 : u ≠ 0 := uniformizer_ratio_residue_ne_zero hs.1 hs'.1 hu
  refine hl.elim fun ρ hρ => ?_
  have hu' : ((C v).b b).1.valuation (s' / s - algebraMap (Qb p) (C v).M (ρ 0)) < 1 := by
    rw [hρ.1]
    exact hu
  have K := kummer_cocycle_at_flag hK hS hp hH hG hN hε hC b
  have e1 : O' = O := K.2.1.unique o' o
  subst e1
  have K1 := (((K.2.2 O' o).2 s hs).2 κ c).2.2.2 s' κ' ρ hs' c' hu' hρ.2.1
  refine K1.imp fun a ha e he => padicInt_eq_of_rootOfUnity_pow_mul_eq hε (hρ.1.trans_ne h0) hρ.2.1 fun m => ?_
  exact (ha e (((K.2.2 O' o).1 e).2 he) m).symm.trans (hρ.2.2 (π e) m)

theorem edge_cocycle_parameter_change (hK : KummerCocycleProperties p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : G.Good p x g)
    (hN : Nodes π x G.c) (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h) {v w : Fin (G.r + 1)} {b1 : FlagAtVertex G v} {b2 : FlagAtVertex G w}
    {t : π.ker} (hE : Edge G b1.1 b2.1 t) {s1 s1' : (C v).M} {s2 s2' : (C w).M} (p1 : (C v).Par b1 s1)
    (p1' : (C v).Par b1 s1') (p2 : (C w).Par b2 s2) (p2' : (C w).Par b2 s2') {θ θ' : E → ℤ_[p]}
    (a : IsThicknessCharacter C ε h b1 b2 t s1 s2 θ) (a' : IsThicknessCharacter C ε h b1 b2 t s1' s2' θ') {u1 u2 : Qb p} {l1 l2 : Γ → ℤ_[p]}
    (k1 : IsPadicKummerCocycle ε u1 l1) (k2 : IsPadicKummerCocycle ε u2 l2)
    (v1 : ((C v).b b1).1.valuation (s1' / s1 - algebraMap (Qb p) (C v).M u1) < 1)
    (v2 : ((C w).b b2).1.valuation (s2' / s2 - algebraMap (Qb p) (C w).M u2) < 1) :
    ∃ m : ℤ_[p], ∀ γ ∈ St G b1.1, θ' γ - θ γ - h v * l1 (π γ) - h w * l2 (π γ) = (chE π γ - 1) * m := by
  obtain ⟨O1, O2, κ1, κ2, o1, o2, c1, c2, d⟩ := a
  obtain ⟨O3, O4, κ3, κ4, o3, o4, c3, c4, d'⟩ := a'
  obtain ⟨m1, e1⟩ := kummerCocycle_sub_parameter_change hK hS hp hH hG hN hε hC p1 p1' o1 o3 c1 c3 k1 v1
  obtain ⟨m2, e2⟩ := kummerCocycle_sub_parameter_change hK hS hp hH hG hN hε hC p2 p2' o2 o4 c2 c4 k2 v2
  have S2 := ((hS hp Γ E π g n α β x k G hH hG hN).2.2.2.2.2.2.2 _ _ _ hE).2
  refine ⟨h v * m1 + h w * m2, fun γ hγ => ?_⟩
  have n1 := as_StEv hS hp hH hG hN b1 hγ
  have n2 := as_StEv hS hp hH hG hN b2 ((S2 _).1 hγ)
  have e3 : π ((t : E)⁻¹ * γ * t) = π γ := by
    rw [map_mul, map_mul, map_inv, show π t = 1 from t.2, inv_one, one_mul, mul_one]
  have q1 : κ3 ⟨γ, n1⟩ - κ1 ⟨γ, n1⟩ - (chE π γ - 1) * m1 = l1 (π γ) := e1 ⟨γ, n1⟩ hγ
  have q2 : κ4 ⟨_, n2⟩ - κ2 ⟨_, n2⟩ - (chE π ((t : E)⁻¹ * γ * t) - 1) * m2 = l2 (π ((t : E)⁻¹ * γ * t)) :=
    e2 ⟨_, n2⟩ ((S2 _).1 hγ)
  rw [chE_eq_of_map_eq e3, e3] at q2
  have q3 : θ γ = _ := d ⟨γ, n1⟩ ⟨_, n2⟩ hγ rfl
  have q4 : θ' γ = _ := d' ⟨γ, n1⟩ ⟨_, n2⟩ hγ rfl
  rw [q3, q4]
  linear_combination (h v : ℤ_[p]) * q1 + (h w : ℤ_[p]) * q2

theorem edge_cocycle_condition_symm (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : G.Good p x g)
    (hN : Nodes π x G.c) {v w : Fin (G.r + 1)} {b1 : FlagAtVertex G v} {b2 : FlagAtVertex G w}
    {t : π.ker} (hE : Edge G b1.1 b2.1 t) {s1 : (C v).M} {s2 : (C w).M} {θ : Γ → ℤ_[p]}
    (a : IsThicknessCharacter C ε h b1 b2 t s1 s2 fun γ => θ (π γ)) : IsThicknessCharacter C ε h b2 b1 t⁻¹ s2 s1 fun γ => θ (π γ) := by
  obtain ⟨O1, O2, κ1, κ2, o1, o2, c1, c2, d⟩ := a
  have S2 := ((hS hp Γ E π g n α β x k G hH hG hN).2.2.2.2.2.2.2 _ _ _ hE).2
  refine ⟨O2, O1, κ2, κ1, o2, o1, c2, c1, fun γ γ' hγ e => ?_⟩
  have e1 : (γ : E) = (t : E)⁻¹ * γ' * t := by rw [e, Subgroup.coe_inv]; group
  have q := d γ' γ ((S2 _).2 (e1 ▸ hγ)) e1
  have e3 : π γ = π γ' := by
    rw [e1, map_mul, map_mul, map_inv, show π t = 1 from t.2, inv_one, one_mul, mul_one]
  beta_reduce at q ⊢
  rw [e3, q, add_comm]

end
end AbsoluteGrothendieck.NodalDataConverse
