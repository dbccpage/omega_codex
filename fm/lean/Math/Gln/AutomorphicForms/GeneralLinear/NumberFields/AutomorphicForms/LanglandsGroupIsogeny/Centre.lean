import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Rigidity

open Filter Topology Matrix Function
open GaussianFoundations.Lie (IsLie)
open ModelCorollaries.Statement (Rep)
open Subgroup (center centralizer)

noncomputable section
namespace GeneralLinearForms.Unique.CentreP

theorem factor {A B V C : Type} [Group A] [TopologicalSpace A] [CompactSpace A] [Group B] [TopologicalSpace B] [T2Space B] [Group C] [TopologicalSpace C]
    [Group V] [TopologicalSpace V] (f : A →ₜ* B) (π : V →ₜ* B) (χ : A →ₜ* C) (k : ∀ a, f a = 1 → χ a = 1) (s : ∀ v, ∃ a, f a = π v) :
    ∃ ψ : V →ₜ* C, ∀ a v, f a = π v → ψ v = χ a := by
  let r := f.toMonoidHom.rangeRestrict
  have c : Continuous r := f.continuous.subtype_mk _
  have su := f.toMonoidHom.rangeRestrict_surjective
  let φ := r.liftOfSurjective su ⟨χ.toMonoidHom, fun a m => k a (congrArg Subtype.val m)⟩
  have e a : φ (r a) = χ a := r.liftOfRightInverse_comp_apply _ _ _ a
  have cφ : Continuous φ := (c.isClosedMap.isQuotientMap c su).continuous_iff.2 (χ.continuous.congr fun a => (e a).symm)
  refine ⟨⟨φ.comp (π.toMonoidHom.codRestrict _ s), cφ.comp (π.continuous.subtype_mk s)⟩, fun a v h => (congrArg φ (Subtype.ext h.symm)).trans (e a)⟩

section
variable (K : Cpt) [ConnectedSpace K] (N : Subgroup K) [nN : N.Normal] (c : IsClosed (N : Set K))
include c
theorem exists_inv_mul_mem_centralizer (x : K) : ∃ n ∈ N, n⁻¹ * x ∈ centralizer (N : Set K) := by
  obtain ⟨O, hO⟩ := (𝓝 (1 : K)).exists_antitone_basis
  have (k : ℕ) : ∃ n ∈ N, ∀ m ∈ N, (m * (n⁻¹ * x))⁻¹ * (n⁻¹ * x * m) ∈ O k := by
    obtain ⟨d, ρ, l⟩ := exists_small K (hO.mem k)
    have := RigidP.isLie_quot K ρ
    have := isClosed_continuousHomKer ρ
    have : (N.map (proj (componentMapKernel ρ)).toMonoidHom).Normal := nN.map _ QuotientGroup.mk_surjective
    have h := GaussianFoundations.Lie.sup_centralizer (N.map (proj (componentMapKernel ρ)).toMonoidHom) (c.isCompact.image (proj (componentMapKernel ρ)).continuous).isClosed
    have : (x : K ⧸ componentMapKernel ρ) ∈ ((⊤ : Subgroup (K ⧸ componentMapKernel ρ)) : Set _) := trivial
    rw [← h, Subgroup.normal_mul] at this
    obtain ⟨_, ⟨n, m, rfl⟩, b, hb, e⟩ := this
    refine ⟨n, m, fun y my => l (QuotientGroup.eq.1 ?_)⟩
    have := hb _ ⟨y, my, rfl⟩
    rw [← eq_inv_mul_iff_mul_eq] at e
    rw [e] at this
    exact this
  choose n m h using this
  obtain ⟨z, zm, φ, mo, t⟩ := c.isCompact.tendsto_subseq m
  refine ⟨z, zm, fun g mg => inv_mul_eq_one.1 (tendsto_nhds_unique ?_ ((hO.tendsto fun k => h k g mg).comp mo.tendsto_atTop))⟩
  exact ((t.inv.mul_const x).const_mul g).inv.mul ((t.inv.mul_const x).mul_const g)

theorem lift_center (h1 : St_char) (x : K) (h : ∀ y, x * y * x⁻¹ * y⁻¹ ∈ N) : ∃ n ∈ N, n⁻¹ * x ∈ center K := by
  obtain ⟨n, m, k⟩ := exists_inv_mul_mem_centralizer K N c x
  refine ⟨n, m, Subgroup.mem_center_iff.2 fun y => (commutatorElement_eq_one_iff_mul_comm.1 (RigidP.central h1 K _ (fun y w => ?_) y)).symm⟩
  obtain ⟨n', m', k'⟩ := exists_inv_mul_mem_centralizer K N c w
  have a : n⁻¹ * x * y * (n⁻¹ * x)⁻¹ * y⁻¹ ∈ N := by
    have := N.mul_mem (N.mul_mem (N.inv_mem m) (h y)) (nN.conj_mem _ (nN.conj_mem _ (nN.conj_mem' _ m x) x) y)
    convert this using 1; group
  have b : n⁻¹ * x * y * (n⁻¹ * x)⁻¹ * y⁻¹ ∈ centralizer (N : Set K) := by
    have := Subgroup.mul_mem _ k ((inferInstance : (centralizer (N : Set K)).Normal).conj_mem _ (Subgroup.inv_mem _ k) y)
    convert this using 1; group
  rw [← mul_inv_cancel_left n' w]
  exact Commute.mul_right (b _ m').symm (k' _ a)
end

variable (G : Cpt)
instance : (G0 G).Normal := GaussianFoundations.Lie.normal_component
theorem closed0 : IsClosed (G0 G : Set G) := isClosed_connectedComponent
instance : ConnectedSpace (G0 G) := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
instance : (Der G).Normal := Subgroup.is_normal_topologicalClosure _
theorem closedD : IsClosed (Der G : Set G) := Subgroup.isClosed_topologicalClosure _
theorem der_le : Der G ≤ G0 G := Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le_left _ _) (closed0 G)
theorem comm_mem {x y : G} (a : x ∈ G0 G) (b : y ∈ G0 G) : x * y * x⁻¹ * y⁻¹ ∈ Der G :=
  Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator a b)

theorem split (h1 : St_char) {x : G} (m : x ∈ G0 G) : ∃ n ∈ Der G, n⁻¹ * x ∈ IdentityComponentCentre₂ G := by
  obtain ⟨n, a, b⟩ := lift_center (G.sub _ (closed0 G)) ((Der G).subgroupOf _) ((closedD G).preimage continuous_subtype_val) h1 ⟨x, m⟩ fun y => comm_mem G m y.2
  exact ⟨n.1, a, (G0 G).mul_mem ((G0 G).inv_mem n.2) m, fun y my => congrArg Subtype.val (Subgroup.mem_center_iff.1 b ⟨y, my⟩)⟩

theorem good (g : G) (N : Subgroup G) (h : IsClosed (N : Set G) ∧ N < Der G ∧ ⁅Der G, N⁆ ≤ N) :
    IsClosed (N.map (MulAut.conj g).toMonoidHom : Set G) ∧ N.map (MulAut.conj g).toMonoidHom < Der G ∧ ⁅Der G, N.map (MulAut.conj g).toMonoidHom⁆ ≤ N.map (MulAut.conj g).toMonoidHom := by
  have e : (Der G).map (MulAut.conj g).toMonoidHom = Der G := Subgroup.Normal.map_conj_eq _ g
  refine ⟨(h.1.isCompact.image (IsTopologicalGroup.continuous_conj g)).isClosed, ?_, ?_⟩
  · rw [← e]; exact (Subgroup.map_lt_map_iff_of_injective (MulAut.conj g).injective).2 h.2.1
  · rw [← e, ← Subgroup.map_commutator]; exact Subgroup.map_mono h.2.2

theorem map_map (g : G) (N : Subgroup G) : (N.map (MulAut.conj g⁻¹).toMonoidHom).map (MulAut.conj g).toMonoidHom = N := by
  rw [Subgroup.map_map]; convert N.map_id; ext; simp [mul_assoc]

theorem map_conj_mem_maximalSubgroups (g : G) {m : Subgroup G} (h : m ∈ Mx G) : m.map (MulAut.conj g).toMonoidHom ∈ Mx G := ⟨good G g m h.1, fun N hN l => by
  have l' := Subgroup.map_mono (f := (MulAut.conj g⁻¹).toMonoidHom) l
  have := map_map G g⁻¹ m
  rw [inv_inv] at this
  rw [this] at l'
  rw [← map_map G g N]
  exact Subgroup.map_mono (h.2 (good G g⁻¹ N hN) l')⟩

theorem normal_flat : (CentralIsogenyKernel G).Normal := by
  have : (⨅ m ∈ Mx G, ⁅Der G, m⁆.topologicalClosure).Normal := ⟨fun x h g => by
    simp only [Subgroup.mem_iInf] at h ⊢
    intro m hm
    refine map_mem_closure (f := fun h => g * h * g⁻¹) (IsTopologicalGroup.continuous_conj g) (h _ (map_conj_mem_maximalSubgroups G g⁻¹ hm)) fun y my => ?_
    have := Subgroup.mem_map_of_mem (MulAut.conj g).toMonoidHom my
    rwa [Subgroup.map_commutator, map_map, show (Der G).map (MulAut.conj g).toMonoidHom = Der G from Subgroup.Normal.map_conj_eq _ g] at this⟩
  unfold CentralIsogenyKernel; infer_instance

theorem conn : IsConnected (Der G : Set G) := by
  let D := G.sub _ (closedD G)
  have c : IsConnected (((G0 D).map (Der G).subtype : Subgroup G) : Set G) := isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have : (G0 D).map (Der G).subtype = Der G := le_antisymm (Subgroup.map_subtype_le _) (Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun x a y b => by
    refine ⟨⟨_, comm_mem G a b⟩, (isPreconnected_range (f := fun z : G0 G => (⟨_, comm_mem G a z.2⟩ : D)) (Continuous.subtype_mk (by fun_prop) _)).subset_connectedComponent
      ⟨1, Subtype.ext (by simp)⟩ ⟨⟨y, b⟩, rfl⟩, rfl⟩) ((@IsClosed.isCompact _ _ _ D.cpt (closed0 D)).image continuous_subtype_val).isClosed)
  rwa [this] at c

theorem td : TotallyDisconnectedSpace (G ⧸ G0 G) := totallyDisconnectedSpace_iff_connectedComponent_singleton.2 <| QuotientGroup.forall_mk.2 fun g => by
  have f (g : G) : ((↑) : G → G ⧸ G0 G) ⁻¹' {↑g} = connectedComponent g := by
    have := (Homeomorph.mulLeft g).isQuotientMap.isCoinducing.preimage_connectedComponent (fun y => by
      rw [← Homeomorph.image_symm, Set.image_singleton]; exact isConnected_singleton) 1
    ext x
    have := Set.ext_iff.1 this (g⁻¹ * x)
    simp only [Set.mem_preimage, Homeomorph.coe_mulLeft, mul_inv_cancel_left, mul_one] at this
    rw [this, Set.mem_preimage, Set.mem_singleton_iff, eq_comm, QuotientGroup.eq]; rfl
  refine QuotientGroup.mk_surjective.preimage_injective ?_
  rw [f, (QuotientGroup.isQuotientMap_mk _).isCoinducing.preimage_connectedComponent (QuotientGroup.forall_mk.2 fun y => f y ▸ isConnected_connectedComponent)]

theorem opn (h11 : St_small) {d} (π : Rep G d) : IsOpen ((G0 G ⊔ componentMapKernel π : Subgroup G) : Set G) := by
  have : TotallyDisconnectedSpace (G.quot _ (closed0 G)) := td G
  have := ((h11 G (G.quot _ (closed0 G)) (proj _) QuotientGroup.mk_surjective).1 d π).preimage (proj _).continuous
  have e := QuotientGroup.comap_map_mk' (G0 G) (componentMapKernel π)
  rw [← e]; exact this

theorem small (N : Subgroup G) {L : Type} [Group L] [TopologicalSpace L] [IsLie L] (ρ : N →ₜ* L) : ∃ (e : ℕ) (π : Rep G e), ∀ x : N, π x = 1 → ρ x = 1 := by
  obtain ⟨V, v, h⟩ := (IsLie.eventually_le_ker ρ.toMonoidHom ρ.continuous).exists_mem_of_smallSets
  obtain ⟨W, w, l⟩ := (mem_nhds_subtype (N : Set G) _ _).1 v
  obtain ⟨e, π, k⟩ := exists_small G w
  exact ⟨e, π, fun x m => h ((componentMapKernel π).subgroupOf N) (fun y my => l (k my)) m⟩

end CentreP
open CentreP
theorem s_centre (h1 : St_char) (h11 : St_small) : St_centre := by
  refine ⟨fun K H _ f s => Set.Subset.antisymm ?_ fun z m => ?_, fun G => ⟨inferInstance, inferInstance, normal_flat G, le_antisymm (sup_le inf_le_left (der_le G)) fun x m => ?_,
    conn G, le_antisymm (Subgroup.topologicalClosure_mono (Subgroup.commutator_mono (der_le G) (der_le G))) (Subgroup.topologicalClosure_mono (Subgroup.commutator_le.2 fun x a y b => ?_)),
    fun N d ρ => ?_, fun χ => ?_⟩⟩
  · rintro _ ⟨x, m, rfl⟩
    refine Subgroup.mem_center_iff.2 (s.forall.2 fun y => ?_)
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 m]
  · obtain ⟨x, rfl⟩ := s z
    obtain ⟨n, a, b⟩ := lift_center K (componentMapKernel f) (isClosed_continuousHomKer f) h1 x fun y => by
      rw [mem_continuousHomKer_iff, map_mul, map_mul, map_mul, ← Subgroup.mem_center_iff.1 m]; simp
    exact ⟨_, b, by simp [mem_continuousHomKer_iff.1 a]⟩
  · obtain ⟨n, a, b⟩ := split G h1 m
    rw [← mul_inv_cancel_left n x]
    exact mul_mem (Subgroup.mem_sup_right a) (Subgroup.mem_sup_left b)
  · obtain ⟨n, a', z⟩ := split G h1 a
    obtain ⟨m, b', w⟩ := split G h1 b
    convert Subgroup.commutator_mem_commutator a' b' using 1
    have e1 := z.2 y b
    have e2 := w.2 n⁻¹ (der_le G (inv_mem a'))
    rw [commutatorElement_def, commutatorElement_def]
    calc _ = n * (n⁻¹ * x * y) * x⁻¹ * y⁻¹ := by group
      _ = n * m * (m⁻¹ * y * n⁻¹) * y⁻¹ := by rw [← e1]; group
      _ = _ := by rw [← e2]; group
  · obtain ⟨e, π, h⟩ := small G N ρ
    exact ⟨e, π, opn G h11 π, h⟩
  · have := IsLie.circle
    obtain ⟨e, π, h⟩ := small G _ χ
    have : CompactSpace (G0 G) := isCompact_iff_compactSpace.1 (closed0 G).isCompact
    obtain ⟨ψ, k⟩ := factor (π.comp (incl (G0 G))) (π.comp (incl (G0 G ⊔ componentMapKernel π))) χ h fun v => by
      have : v.1 ∈ ((G0 G ⊔ componentMapKernel π : Subgroup G) : Set G) := v.2
      rw [Subgroup.normal_mul] at this
      obtain ⟨a, ma, b, mb, e⟩ := this
      exact ⟨⟨a, ma⟩, show π a = π v by rw [← e, map_mul, mem_continuousHomKer_iff.1 mb, mul_one]⟩
    exact ⟨_, ψ, ⟨inferInstance, opn G h11 π⟩, fun x v e => k x v (congrArg π e.symm)⟩
end GeneralLinearForms.Unique
