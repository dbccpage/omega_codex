import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePunctureFrameStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Heis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.TransferModP

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.MarkedGraphOfGroups Multiplicative
variable {p : ℕ} [Fact p.Prime]

def heisenbergCenterHom : Multiplicative (ZMod p) →* grp_Heis p :=
  MonoidHom.mk' (fun c => ⟨0, 0, c.toAdd⟩) fun a b => by rw [grp_heis_mul]; ext <;> simp
theorem conj_heisenbergCenterHom (c : ZMod p) (q : grp_Heis p) : q * heisenbergCenterHom (ofAdd c) * q⁻¹ = heisenbergCenterHom (ofAdd c) := by
  ext <;> simp [heisenbergCenterHom, grp_heis_mul, grp_heis_inv]; ring
theorem exists_heisenberg_surface_relation {g n : ℕ} (ξ : Fin n → ZMod p) (h : g = 0 → ∑ j, ξ j = 0) :
    ∃ a b : Fin g → grp_Heis p, CuspedSurfaceGroupWeights.rel a b (fun j => heisenbergCenterHom (ofAdd (ξ j))) = 1 := by
  have e : (List.ofFn fun j => heisenbergCenterHom (ofAdd (ξ j))).prod = heisenbergCenterHom (ofAdd (∑ j, ξ j)) := by
    rw [ofAdd_sum, ← List.prod_ofFn, map_list_prod, List.map_ofFn]; rfl
  unfold CuspedSurfaceGroupWeights.rel
  rw [e]
  cases g with
  | zero => exact ⟨1, 1, by simp [h rfl]⟩
  | succ g =>
    refine ⟨Fin.cons ⟨1, 0, 0⟩ 1, fun _ => ⟨0, -∑ j, ξ j, 0⟩, ?_⟩
    rw [grp_list_single _ 0 fun j hj => by obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj; simp]
    ext <;> simp [heisenbergCenterHom, grp_heis_mul, grp_heis_inv, grp_heis_one]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] {k n : ℕ}
theorem exists_vertex_hom_heisenberg {x : Fin n → F} (G : CuspidalGraphOfGroups F k n) (hS : G.Str p x) (hM : G.IsMarkedGraph p x) (w : GraphFlag k n → ZMod p) (v : Fin (G.r + 1))
    (h : G.gv v = 0 → ∑ j, w (G.ev v j).1 = 0) : ∃ φ : G.D v →* grp_Heis p, IsLocallyConstant φ ∧
      ∀ b (d : G.D v), G.vx b = v → d.1 = G.y b → φ d = heisenbergCenterHom (ofAdd (w b)) := by
  obtain ⟨u, hu⟩ := hM.1
  obtain ⟨hc, hm, -⟩ := hS.1 v
  have := grp_heis_finite p
  obtain ⟨a, b, hr⟩ := exists_heisenberg_surface_relation (fun j => PadicInt.toZMod (u v : ℤ_[p]) * w (G.ev v j).1) fun h0 => by rw [← Finset.mul_sum, h h0, mul_zero]
  obtain ⟨φ, ⟨h1, -, -, h2⟩, -⟩ := hm.2.2.2 _ (grp_heis_pgroup p) a b _ hr
  refine ⟨φ, h1, fun b y hb hy => ?_⟩
  obtain ⟨j, hj⟩ := (G.ev v).surjective ⟨b, hb⟩
  obtain ⟨d, hd, hp⟩ := hu v j
  have h2 := h2 j
  simp only [hj] at hp h2
  obtain ⟨e, he, e1, e2⟩ := padicPower_symm hp
  have hD : ∀ s, e s ∈ G.D v := fun s => Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (by
    rw [e1]; exact mul_mem (mul_mem (inv_mem hd) (G.z v j).2) hd)) hc (padicInt_hom_mem_cyc p e he s)
  let : TopologicalSpace (grp_Heis p) := ⊥
  have : DiscreteTopology (grp_Heis p) := ⟨rfl⟩
  have := padicInt_hom_ext_one p (φ.comp (e.codRestrict _ hD)) (heisenbergCenterHom.comp (AddMonoidHom.toMultiplicative
    ((AddMonoidHom.mulRight (PadicInt.toZMod (u v : ℤ_[p]) * w b)).comp (PadicInt.toZMod (p := p)).toAddMonoidHom)))
    (h1.continuous.comp (he.subtype_mk _))
    (((OrthogonalProcyclicFiniteness₂.isLocallyConstant_toZMod₂ p).comp fun t => heisenbergCenterHom (ofAdd (t * (PadicInt.toZMod (u v : ℤ_[p]) * w b)))).continuous)
    (by
      rw [MonoidHom.comp_apply, show e.codRestrict _ hD (ofAdd 1) = (⟨d, hd⟩ : G.D v)⁻¹ * G.z v j * (⟨d, hd⟩ : G.D v)⁻¹⁻¹ from
        Subtype.ext (by simpa using e1), map_mul, map_mul, map_inv φ _⁻¹, h2, conj_heisenbergCenterHom]
      simp) (ofAdd ((u v)⁻¹ : ℤ_[p]ˣ))
  rw [show y = e.codRestrict _ hD (ofAdd ((u v)⁻¹ : ℤ_[p]ˣ)) from Subtype.ext (hy.trans e2.symm)]
  refine this.trans (congrArg (fun t => heisenbergCenterHom (ofAdd t)) ?_)
  show PadicInt.toZMod (((u v)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (PadicInt.toZMod (u v : ℤ_[p]) * w b) = w b
  rw [← mul_assoc, ← map_mul]
  simp

omit [Fact p.Prime] [T2Space F] in
theorem card_genus_zero_vertices_lt_edges {g : ℕ} {x : Fin 1 → F} (G : CuspidalGraphOfGroups F k 1) (hS : G.Str p x) (hC : G.Cnt g) (hg : 2 ≤ g) (hk : 0 < k) :
    Fintype.card {v // G.gv v = 0} < k := by
  have h1 : ∑ v, G.nv v = 2 * k + 1 := by
    have := Fintype.card_congr ((Equiv.sigmaCongrRight G.ev).trans (Equiv.sigmaFiberEquiv G.vx))
    simpa [mul_comm] using this
  have h2 : ∑ v, (1 + 2 * if G.gv v = 0 then 1 else 0) ≤ ∑ v, G.nv v := Finset.sum_le_sum fun v _ => by
    have := (hS.1 v).2.1.1; have := (hS.1 v).2.1.2.1; split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, ← Fintype.card_subtype] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.cast_id] at h2
  by_contra h
  have hr : G.r = 0 := by omega
  have h3 := Fintype.card_subtype_le fun v => G.gv v = 0
  rw [Fintype.card_fin] at h3
  obtain ⟨v, hv⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card {v // G.gv v = 0} by omega)
  have : ∑ v, G.gv v = 0 := Finset.sum_eq_zero fun v' _ => by rwa [show v' = v from Fin.ext (by omega)]
  unfold CuspidalGraphOfGroups.Cnt at hC
  omega

theorem onePunctureCurves_ND_holds : EdgeSurvivesCapping := by
  intro p _ F _ _ _ _ _ _ g k x G _ _ hg hk ⟨hS, _, _, hC, hP, hM⟩
  let W : GraphFlag k 1 → (Fin k → ZMod p) →ₗ[ZMod p] ZMod p := Sum.elim (fun b => if b.2 then .proj b.1 else -.proj b.1) 0
  obtain ⟨a, ha, a0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := LinearMap.pi fun v : {v // G.gv v = 0} => ∑ j, W (G.ev v j).1) (by simpa using card_genus_zero_vertices_lt_edges G hS hC hg hk))
  choose φ h1 h2 using fun v => exists_vertex_hom_heisenberg G hS hM (W · a) v fun h => by simpa using congrFun ha ⟨v, h⟩
  have := grp_heis_finite p
  obtain ⟨⟨ψ, q⟩, ⟨h3, -, h4, -⟩, -⟩ := hP _ (grp_heis_pgroup p) φ 1 h1 fun e => by
    rw [h2 _ _ _ rfl rfl, h2 _ _ _ rfl rfl]; simp [W]
  have h5 : ∀ b, ψ (G.y b) = heisenbergCenterHom (ofAdd (W b a)) := fun b => (h4 _ (G.yD b)).trans (by rw [h2 _ _ _ rfl rfl, conj_heisenbergCenterHom])
  obtain ⟨e, he⟩ := Function.ne_iff.1 a0
  refine ⟨e, ⟨⟨ψ.ker, h3.isOpen_fiber 1⟩, ψ.normal_ker⟩, ?_, fun h => he ?_⟩
  · have := ψ.map_isConj (hM.2 0)
    rw [h5] at this
    show ψ _ = 1
    exact Eq.symm (by simpa [W] using this)
  · simpa [W, heisenbergCenterHom, grp_heis_one] using congrArg grp_Heis.c ((h5 _).symm.trans h)
end ProPGrothendieck.SurfaceGroupOuterActions.K
