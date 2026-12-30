import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Nonvanishing
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.Theta
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod.Point
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] (P : Point V 𝔏 ι) {N L : Subgroup (𝔾 p)} {S : Set (Place p)} {χ : 𝔾 p → Cˣ}

theorem ne_zero (hχ : P.Twist L S χ) (hN : P.Ok N) (le : N ≤ L) :
    ∃ S' ψ x, IsLevel P.K S' ∧ S ⊆ S' ∧ P.Wide N S' ∧ Toral P.K S' ∅ ψ ∧ Inv L x ∧ P.z N S' (χ * ψ) x ≠ 0 := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] ℂ_[p] C
  have ok := hχ.ok
  obtain ⟨L, rfl⟩ := P.exists_field ok
  obtain ⟨N, rfl⟩ := P.exists_field hN
  have := P.isOver ok
  have := P.isOver hN
  have := Fact.mk hχ.level
  have := Fam.level_up (L := N) le S
  obtain ⟨U, lev, wU⟩ := P.exists_wide hN
  rw [P.K_eq] at lev ⊢
  have : Fact (IsLevel N.toSubgroup (S ∪ U)) := ⟨this.1.union (Fam.level_up (P.le hN) U (k := ⟨lev⟩)).1.1⟩
  obtain ⟨T, lK, lN, sub, pr⟩ := P.exists_primitive hN (S := S ∪ U) (P.S₀_eq ▸ hχ.sub.trans Set.subset_union_left)
  rw [Set.union_subset_iff] at sub
  have := Fam.level_up (P.le ok) T
  have tN : P.Twist N.toSubgroup T χ := ⟨hN, lN.1, hχ.sub.trans sub.1, P.wide_mono wU hN hN le_rfl sub.2,
    fun a ha b hb => hχ.isChar a (le ha) b (le hb), hχ.cont.mono le, fun g m => hχ.small g (le m),
    fun w n g i m => hχ.unr w (fun k => n (sub.1 k)) g i (le m)⟩
  obtain ⟨_, _, iL⟩ := P.exists_is hχ
  obtain ⟨b, χ₀, i⟩ := P.exists_is tN
  have wide := P.mv_wide tN b
  obtain ⟨n, q, F, h, ell, hF⟩ := exists_free_edge O (Fam.edge D.B D.K T)
  have hom := h.comp (Fam.isHom_map D.B (P.le hN) (subset_refl T))
  have mp (g) : Cl.map (P.le hN) (subset_refl T) (toCl N.toSubgroup T g) = toCl D.K.toSubgroup T ⟨g, P.le hN g.2⟩ :=
    congrArg (toCl _ T) (Subtype.ext (by simp))
  have fr := (P.mv hN b).frequently_isUnit wide hom ((toCl_surjective _ _).forall.2 fun g =>
    (ell (Cl.map (P.le hN) (subset_refl T) (toCl N.toSubgroup T g))).trans (by
      rw [mp]; simp only [Base.edge_ℓ, Base.HasEll.ellOn_apply]))
    (fun t => (congrArg Bdry.Primitive (Edge.map_map (h := Fam.isHom_map D.B (P.le hN) (subset_refl T)) (f := .id O.WW) h (.id _) hom _)).mp
      (hF _ (pr b t).2)) χ₀
  have st := ((h.comp (Fam.isHom_map D.B (P.le ok) (subset_refl T))).tendsto (C := C)).eventually
    (P.E.exists_stable 𝔏 (P.isBlk_blk ok iL) T N true)
  have gd : ∀ᶠ ξ in (Fam.edge D.B N T).near C, ∀ v, Multivectors.Good (P.blk hN b ξ v) :=
    Filter.eventually_all.2 fun v => by apply Multivectors.eventually_good; exact Multivectors.isLocal_edge_locs v
  obtain ⟨θ, un, ⟨x, inv, -, hx⟩, good⟩ := (fr.and_eventually (st.and ((hom.tendsto_affine (C := C) χ₀).eventually gd))).exists
  let ψ₀ := θ.comp (q.comp (Cl.map (K := D.K.toSubgroup) (P.le hN) (subset_refl T)))
  obtain ⟨a, ha⟩ := hx N le_rfl le _ (P.isBlk_blk hN (i.mul (ψ₀ := ψ₀) fun g => by
    rw [Function.comp, cl_of_mem (le g.2)]; rfl))
  refine ⟨T, tw (fun g => (q (cl _ T g)).toAdd) θ, x, lK.1, sub.1, tN.wide,
    ⟨_, inferInstance, _, θ, ⟨fun a ha b hb => ?_, ?_, fun w n g k m => ?_⟩, fun _ m => m.elim, rfl⟩, inv, ?_⟩
  · rw [cl_of_mem ha, cl_of_mem hb, cl_of_mem (mul_mem ha hb), ← toAdd_mul, ← map_mul, ← map_mul]; rfl
  · exact continuousOn_iff_continuous_restrict.2 ((continuous_toAdd.comp (map_continuous (q.comp (toCl _ T)))).congr fun g =>
      congrArg (fun c => (q c).toAdd) (cl_coe g).symm)
  · rw [cl_of_mem m, toCl_inertia n (x := ⟨g, m⟩) k, map_one]; rfl
  rw [P.z_eq hN (i.mul (ψ₀ := ψ₀) fun g => by rw [tw, cl_of_mem (K := D.K.toSubgroup) (P.le hN g.2)]; exact congrArg (θ ∘ q) (mp g).symm),
    form, if_pos good, ha _ (((P.mv hN b).analytic T wide).alt _ _)]
  exact mul_ne_zero a.ne_zero (un true).ne_zero

end ArtinSoluble.L.Purity₂.Mod.Point
