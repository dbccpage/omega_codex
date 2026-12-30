import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.KummerCocycles.FlagCocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.ThicknessClass

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (MarkedSurfaceExtensionHypotheses Nod)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ+ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ProfiniteInt₂ˣ}

theorem eq_zero_of_rootsOfUnity_pow_eq_one (hε : IsCompatiblePrimitiveRootSystem₃ ε) {a : ProfiniteInt₂} (h : ∀ m : ℕ+, (1 : Qb p) = ε m ^ ex a m * 1) : a = 0 :=
  profiniteInt_ext_toZMod fun m => by
    rw [map_zero, ← ex_cast, ZMod.natCast_eq_zero_iff]
    exact (hε.1 m).dvd_of_pow_eq_one _ (by simpa using (h m).symm)

theorem kummerCocycle_sub_eq_coboundary (hK : KummerCocycleProperties p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsAffineMarkedExtension p π α β x) (hG : Nod p π x g G) (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsCurveStabilizerProfinite C ε h) {v : Fin (G.r + 1)} {b : FlagAtVertex G v} {s : (C v).M}
    (hs : (C v).Par b s) {O O' : ValuationSubring (Fx (C v).π)} (o : (C v).IsPlaceWithCyclicStabiliser (inc G v) b (yAt G v b) O)
    (o' : (C v).IsPlaceWithCyclicStabiliser (inc G v) b (yAt G v b) O') {κ κ' : VertexStabiliser₂ G v → ProfiniteInt₂} (a : IsKummerCocycleAt (C v) ε O s κ)
    (a' : IsKummerCocycleAt (C v) ε O' s κ') : ∃ m : ProfiniteInt₂, ∀ e : VertexStabiliser₂ G v, (e : E) ∈ St G b.1 → κ' e - κ e = (chF π e - 1) * m := by
  have K := flag_kummerCocycle_laws hK hS hp hH hG hε hC b
  have e1 : O' = O := K.2.1.unique o' o
  subst e1
  have K1 := (((K.2.2 O' o).2 s hs).2 κ a).2.2.2 s κ' (fun _ => 1) hs a' (valuation_div_self_sub_one_lt_one _ hs.1.1) fun _ _ => one_pow _
  refine K1.imp fun m hm e he => sub_eq_zero.1 (eq_zero_of_rootsOfUnity_pow_eq_one hε fun l => ?_)
  exact (map_one (π e : padicAbsGaloisGroup p)).symm.trans (hm e (((K.2.2 O' o).1 e).2 he) l)

theorem edgeThicknessClass_of_parameterKummerCocycle (hK : KummerCocycleProperties p) (hS : Stab_Cut p) : EdgeThicknessClass₂ p := by
  classical
  intro hp Γ E _ _ _ _ _ _ π g n α β x k G ε C h hH0 hG hε hC v w b1 b2 t hE
  have hH := affineMarkedExtension_of_hyperbolic hH0
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have S := (hS hp Γ E π g n α β x k G hH hG).2.2.2.2.2.2.2
  have S2 := S.2 _ _ _ hE
  have K1 := flag_kummerCocycle_laws hK hS hp hH hG hε hC b1
  have K2 := flag_kummerCocycle_laws hK hS hp hH hG hε hC b2
  have m1 := flagStabilizer_le_of_affineMarked hS hp hH hG b1
  have m2 : ∀ {γ : E}, γ ∈ St G b1.1 → (t : E)⁻¹ * γ * t ∈ VertexStabiliser₂ G w := fun hγ =>
    flagStabilizer_le_of_affineMarked hS hp hH hG b2 ((S2.2 _).1 hγ)
  have hχ : ∀ γ : E, chF π ((t : E)⁻¹ * γ * t) = chF π γ := fun γ => congrArg (fun s : Γ => chA p (s : padicAbsGaloisGroup p)) (by
    have q : π t = 1 := t.2
    rw [map_mul, map_mul, map_inv, q, inv_one, one_mul, mul_one])
  refine ⟨m1, S2.2, (S.1 _).2.2.1, (S.1 _).2.2.2.1, K1.1, fun s1 s2 p1 p2 => ⟨?_, fun θ hθ => ?_⟩⟩
  · refine K1.2.1.exists.elim fun O1 o1 => K2.2.1.exists.elim fun O2 o2 => ?_
    refine ((K1.2.2 O1 o1).2 s1 p1).1.elim fun κ1 k1 => ((K2.2.2 O2 o2).2 s2 p2).1.elim fun κ2 k2 => ?_
    refine ⟨fun e => if H : e ∈ St G b1.1 then h v * κ1 ⟨e, m1 H⟩ + h w * κ2 ⟨_, m2 H⟩ else 0,
      O1, O2, κ1, κ2, o1, o2, k1, k2, fun γ γ' hγ e => ?_⟩
    have e3 : γ' = ⟨_, m2 hγ⟩ := Subtype.ext e
    rw [e3]
    exact dif_pos hγ
  refine hθ.elim fun O1 a => a.elim fun O2 a => a.elim fun κ1 a => a.elim fun κ2 a => ?_
  have o1 := a.1
  have o2 := a.2.1
  have A1 := ((K1.2.2 O1 o1).2 s1 p1).2 κ1 a.2.2.1
  have A2 := ((K2.2.2 O2 o2).2 s2 p2).2 κ2 a.2.2.2.1
  have B1 := (K1.2.2 O1 o1).1
  have B2 := (K2.2.2 O2 o2).1
  have hθ1 : ∀ (γ : E) (H : γ ∈ St G b1.1), θ γ = h v * κ1 ⟨γ, m1 H⟩ + h w * κ2 ⟨_, m2 H⟩ := fun γ H =>
    a.2.2.2.2 ⟨γ, m1 H⟩ ⟨_, m2 H⟩ H rfl
  refine ⟨?_, fun γ hγ γ' hγ' => ?_, fun d hd => ?_, fun θ' hθ' => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have c1 : Continuous fun γ : (St G b1.1 : Set E) => κ1 ⟨γ.1, m1 γ.2⟩ :=
      A1.1.comp_continuous (continuous_subtype_val.subtype_mk _) fun γ => (B1 _).2 γ.2
    have c2 : Continuous fun γ : (St G b1.1 : Set E) => κ2 ⟨_, m2 γ.2⟩ :=
      A2.1.comp_continuous (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)
        fun γ => (B2 _).2 ((S2.2 _).1 γ.2)
    exact ((continuous_const.mul c1).add (continuous_const.mul c2)).congr fun γ => (hθ1 γ.1 γ.2).symm
  · have q1 := A1.2.1 ⟨γ, m1 hγ⟩ ⟨γ', m1 hγ'⟩ ((B1 _).2 hγ) ((B1 _).2 hγ')
    have q2 := A2.2.1 ⟨_, m2 hγ⟩ ⟨_, m2 hγ'⟩ ((B2 _).2 ((S2.2 _).1 hγ)) ((B2 _).2 ((S2.2 _).1 hγ'))
    have e1 : (⟨_, m2 ((St G b1.1).mul_mem hγ hγ')⟩ : VertexStabiliser₂ G w) = ⟨_, m2 hγ⟩ * ⟨_, m2 hγ'⟩ := Subtype.ext (by
      change (t : E)⁻¹ * (γ * γ') * t = (t : E)⁻¹ * γ * t * ((t : E)⁻¹ * γ' * t); group)
    have e2 : (⟨_, m1 ((St G b1.1).mul_mem hγ hγ')⟩ : VertexStabiliser₂ G v) = ⟨_, m1 hγ⟩ * ⟨_, m1 hγ'⟩ := rfl
    replace q2 := q2.trans (congrArg (fun c => κ2 ⟨_, m2 hγ⟩ + c * κ2 ⟨_, m2 hγ'⟩) (hχ γ))
    rw [hθ1 _ ((St G b1.1).mul_mem hγ hγ'), hθ1 γ hγ, hθ1 γ' hγ', e1, e2, q1, q2]
    change h v * (_ + chF π γ * _) + _ = _
    ring
  · have hd1 : (d : E) ∈ St G b1.1 :=
      (Subgroup.mem_inf.1 ((S.1 b1.1).2.2.2.1.symm ▸ ⟨d, hd, rfl⟩ : _ ∈ St G b1.1 ⊓ π.ker)).1
    refine (exists_profinitePow_of_mem_procyclic hd).elim fun c hc => ?_
    have hi : PwA (G.y b2.1) (-c) (t⁻¹ * d * t⁻¹⁻¹) := by
      have q := profinitePow_conj t⁻¹ hc
      rw [eq_inv_of_mul_eq_one_right S2.1, show t⁻¹ * (t * G.y b2.1 * t⁻¹)⁻¹ * t⁻¹⁻¹ = (G.y b2.1)⁻¹ by group] at q
      obtain ⟨c1, hc1⟩ := exists_profinitePow (G.y b2.1) 1
      simpa using profinitePow_trans (profinitePow_neg (profinitePow_one_self_of_profinitePow hc1)) q
    have hD1 : d ∈ G.D v := mem_vertexGroup_of_affineMarked hS hp hH hG (m1 hd1)
    have hD2 : t⁻¹ * d * t⁻¹⁻¹ ∈ G.D w := Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.2 (yAt G w b2).2) (hG.1.1 w).1 (profinitePow_mem_procyclic hi)
    have q1 := A1.2.2.1 c ⟨d, hD1⟩ (profinitePow_vertexGroup_of_affineMarked hH hG hc)
    have q2 := A2.2.2.1 (-c) ⟨_, hD2⟩ (profinitePow_vertexGroup_of_affineMarked hH hG hi)
    have q3 := a.2.2.2.2 (inc G v ⟨d, hD1⟩) (inc G w ⟨_, hD2⟩) hd1 (by
      change (t : E)⁻¹ * d * (t : E)⁻¹⁻¹ = (t : E)⁻¹ * d * t; rw [inv_inv])
    rw [as_inc_val, q1, q2, add_neg_cancel] at q3
    exact q3
  · refine hθ'.elim fun O3 a' => a'.elim fun O4 a' => a'.elim fun κ3 a' => a'.elim fun κ4 a' => ?_
    refine (kummerCocycle_sub_eq_coboundary hK hS hp hH hG hε hC p1 o1 a'.1 a.2.2.1 a'.2.2.1).elim fun c1 h1 => ?_
    refine (kummerCocycle_sub_eq_coboundary hK hS hp hH hG hε hC p2 o2 a'.2.1 a.2.2.2.1 a'.2.2.2.1).elim fun c2 h2 => ?_
    refine ⟨h v * c1 + h w * c2, fun γ hγ => ?_⟩
    have q1 := h1 ⟨γ, m1 hγ⟩ hγ
    have q2 := h2 ⟨_, m2 hγ⟩ ((S2.2 _).1 hγ)
    have q3 : θ' γ = _ := a'.2.2.2.2 ⟨γ, m1 hγ⟩ ⟨_, m2 hγ⟩ hγ rfl
    replace q2 := q2.trans (congrArg (fun c => (c - 1) * c2) (hχ γ))
    change _ = (chF π γ - 1) * c1 at q1
    rw [q3, hθ1 γ hγ]
    linear_combination (h v : ProfiniteInt₂) * q1 + (h w : ProfiniteInt₂) * q2

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
