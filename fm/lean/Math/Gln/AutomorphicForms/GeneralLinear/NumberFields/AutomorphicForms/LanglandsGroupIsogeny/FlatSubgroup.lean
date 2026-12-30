import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.CharacterStabiliserLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.GoursatLemma

open Filter Topology Function
open ModelCorollaries.Statement (Rep)
open Subgroup (zpowers)

noncomputable section
namespace GeneralLinearForms.Unique
open FullP CosetP CharacterStabilisers
namespace IsoP
variable {K G : Cpt}

theorem flat_closed (G : Cpt) : IsClosed (CentralIsogenyKernel G : Set G) := by
  refine ((isClosed_connectedComponent.inter (Set.isClosed_centralizer _)).inter isClosed_closure).inter ?_
  simp only [Subgroup.coe_toSubmonoid, Subgroup.coe_iInf]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closure

variable (i : K →ₜ* G)
theorem map_cl (N : Subgroup K) : N.topologicalClosure.map i.toMonoidHom = (N.map i.toMonoidHom).topologicalClosure :=
  SetLike.coe_injective (i.continuous.isClosedMap.closure_image_eq_of_continuous i.continuous _).symm

theorem flat_iff (j : Injective i.toMonoidHom) (e : (G0 K).map i.toMonoidHom = G0 G) (x : K) : x ∈ CentralIsogenyKernel K ↔ i x ∈ CentralIsogenyKernel G := by
  have d : (Der K).map i.toMonoidHom = Der G := by rw [map_cl, Subgroup.map_commutator, e]
  have mem (N : Subgroup K) : x ∈ N ↔ i x ∈ N.map i.toMonoidHom := (Subgroup.mem_map_iff_mem j).symm
  have p (N : Subgroup K) : (IsClosed (N.map i.toMonoidHom : Set G) ∧ N.map i.toMonoidHom < Der G ∧ ⁅Der G, N.map i.toMonoidHom⁆ ≤ N.map i.toMonoidHom) ↔
      IsClosed (N : Set K) ∧ N < Der K ∧ ⁅Der K, N⁆ ≤ N := by
    rw [← d, ← Subgroup.map_commutator, Subgroup.map_le_map_iff_of_injective j, Subgroup.map_lt_map_iff_of_injective j]
    exact and_congr_left' (i.continuous.isClosedEmbedding j).isClosed_iff_image_isClosed.symm
  have s {N : Subgroup G} (l : N < Der G) : ∃ M : Subgroup K, M.map i.toMonoidHom = N :=
    ⟨_, Subgroup.map_comap_eq_self (l.le.trans (d ▸ Subgroup.map_le_range _ _))⟩
  have mx (N : Subgroup K) : N.map i.toMonoidHom ∈ Mx G ↔ N ∈ Mx K := and_congr (p N) ⟨fun h M a b =>
    (Subgroup.map_le_map_iff_of_injective j).1 (h ((p M).2 a) (Subgroup.map_mono b)), fun h M a b => by
      obtain ⟨M, rfl⟩ := s a.2.1
      exact Subgroup.map_mono (h ((p M).1 a) ((Subgroup.map_le_map_iff_of_injective j).1 b))⟩
  have c (N : Subgroup K) : x ∈ ⁅Der K, N⁆.topologicalClosure ↔ i x ∈ ⁅Der G, N.map i.toMonoidHom⁆.topologicalClosure := by
    rw [mem, map_cl, Subgroup.map_commutator, d]
  simp only [CentralIsogenyKernel, Subgroup.mem_inf, Subgroup.mem_iInf]
  refine and_congr (and_congr (and_congr ((mem _).trans (by rw [e])) ⟨fun h y m => ?_, fun h y m => j ?_⟩) ((mem _).trans (by rw [d])))
    ⟨fun h m k => ?_, fun h m k => (c m).2 (h _ ((mx m).2 k))⟩
  · obtain ⟨y, n, rfl⟩ := e.ge m
    exact (map_mul i y x).symm.trans ((congrArg i (h y n)).trans (map_mul i x y))
  · exact (map_mul i y x).trans ((h _ (e.le ⟨y, m, rfl⟩)).trans (map_mul i x y).symm)
  · obtain ⟨M, rfl⟩ := s k.1.2.1
    exact (c M).1 (h M ((mx M).1 k))
end IsoP
open IsoP

theorem s_iso : St_iso := by
  intro G G' Γ _ γ γ' S hS Φ ⟨h, _⟩
  have fl (p) (m : p ∈ Φ) : p.1 ∈ CentralIsogenyKernel G ↔ p.2 ∈ CentralIsogenyKernel G' := by
    obtain ⟨-, φ, e⟩ := h
    obtain ⟨x, rfl⟩ := (e p).1 m
    let K := G.sub _ (isClosed_continuousHomKer γ)
    have : ConnectedSpace K := isConnected_iff_connectedSpace.1 hS.1.2
    have t : G0 K = ⊤ := SetLike.coe_injective (PreconnectedSpace.connectedComponent_eq_univ (1 : K))
    refine (flat_iff (K := K) (incl _) Subtype.val_injective ?_ x).symm.trans
      (flat_iff (K := K) ((incl _).comp (φ : componentMapKernel γ →ₜ* componentMapKernel γ')) (Subtype.val_injective.comp φ.injective) ?_ x)
    · rw [t, CyclicP.identityComponent_eq_ker hS.1]
      exact Subgroup.ext fun y => ⟨fun ⟨z, _, e⟩ => e ▸ z.2, fun m => ⟨⟨y, m⟩, trivial, rfl⟩⟩
    · rw [t, CyclicP.identityComponent_eq_ker hS.2.1]
      exact Subgroup.ext fun y => ⟨fun ⟨z, _, e⟩ => e ▸ (φ z).2, fun m => ⟨φ.symm ⟨y, m⟩, trivial, congrArg Subtype.val (φ.apply_symm_apply _)⟩⟩
  refine ⟨fl, fun Q _ _ up => ?_⟩
  obtain ⟨-, cA, AZ, ΦQ, AQ, onto, sg⟩ := id up
  have k1 {a} (m : a ∈ CentralIsogenyKernel G) : γ a = 1 := (CyclicP.identityComponent_eq_ker hS.1).le (AZ m).1
  have T : (Q.topologicalClosure : Set (G × G')) ⊆ Prod.snd '' {z : G × G × G' | z.1 ∈ CentralIsogenyKernel G ∧ S (z.1 * z.2.1) z.2.2} :=
    closure_minimal (fun p m => by
      obtain ⟨a, ha, s⟩ := sg p m
      exact ⟨(a, p), ⟨ha, by simpa using s.2 _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))⟩, rfl⟩)
      (continuous_snd.isClosedMap _ ((cA.preimage continuous_fst).inter
        (hS.2.2.1.closed.preimage (f := fun z : G × G × G' => (z.1 * z.2.1, z.2.2)) (by fun_prop))))
  have l := Q.le_topologicalClosure
  obtain ⟨e, he⟩ := AdjointP.goursat Q.topologicalClosure isClosed_closure (CentralIsogenyKernel G) (CentralIsogenyKernel G') cA (flat_closed G') (fun g => (onto g).imp fun _ m => l m)
    (fun g' => by
      obtain ⟨g, e⟩ := hS.1.1 (γ' g')
      obtain ⟨y, m⟩ := onto g
      obtain ⟨x, n⟩ := ex2 h (show y⁻¹ * g' ∈ componentMapKernel γ' by rw [mem_continuousHomKer_iff, map_mul, map_inv, ← e, ← P.same (upto_le hS h up m), inv_mul_cancel])
      exact ⟨_, l (by simpa using mul_mem m (ΦQ n))⟩) fun p m => by
    have q (k : p.2 ∈ componentMapKernel γ') : p.1 ∈ CentralIsogenyKernel G ↔ p.2 ∈ CentralIsogenyKernel G' := by
      obtain ⟨x, n⟩ := ex2 h k
      obtain ⟨⟨a, _⟩, ⟨ha, s⟩, rfl⟩ := T (mul_mem m (inv_mem (l (ΦQ n))))
      have : a * (p.1 * x⁻¹) = 1 := eq_one hS.2.2.1 (by simpa using s)
      rw [← mul_assoc, mul_inv_eq_one] at this
      exact (mul_mem_cancel_left ha).symm.trans (this ▸ fl _ n)
    refine ⟨fun a => (q ?_).1 a, fun a => (q ((CyclicP.identityComponent_eq_ker hS.2.1).le a.1.1.1)).2 a⟩
    obtain ⟨⟨b, _⟩, ⟨hb, s⟩, rfl⟩ := T m
    exact (hS.2.2.1.same _ _ s).symm.trans (k1 (mul_mem hb a))
  refine ⟨e, fun g => ?_⟩
  obtain ⟨g', m⟩ := onto g
  obtain ⟨a, ha, s⟩ := sg _ m
  obtain ⟨a', n⟩ := Φ_G0 hS h (AZ ha).1
  have q : (a, a')⁻¹ * ((a, 1) * (g, g')) = (g, a'⁻¹ * g') := by simp
  exact ⟨_, s.2 _ (q ▸ mul_mem (Subgroup.mem_sup_right (inv_mem n)) (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))),
    he _ (l (q ▸ mul_mem (inv_mem (ΦQ n)) (mul_mem (AQ a ha) m)))⟩

end GeneralLinearForms.Unique
