import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Evaluation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.PolarVectors
noncomputable section
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass.Tr
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} (F : Model 𝔈 K) (s : Bool)

def jac : Matrix (Fin F.a) (Fin F.a) ℂ_[p] := (𝔈.per s s)⁻¹ • .of fun i j => embIn ℂ_[p] (F.emb (s, i)) (F.b j)
theorem det_jac : (jac F s).det ≠ 0 := by
  have u : IsUnit (Matrix.of fun i j => embIn ℂ_[p] (F.emb (s, i)) (F.b j)) := Matrix.linearIndependent_rows_iff_isUnit.1
    (LocalModelProperties.indep F.le (fun k => ⟨_, F.sum_repr k⟩) (F.emb.injective.comp (Prod.mk_right_injective s)) (F.side_emb s))
  rw [jac, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (𝔈.per_ne_zero s s))) ((Matrix.isUnit_iff_isUnit_det _).1 u).ne_zero
theorem l_eq (i x) : F.l (F.emb (s, i)) x = ∑ j, jac F s i j * 𝔈.coord s s (x j) := Finset.sum_congr rfl fun j _ => by
  have := 𝔈.per_ne_zero s s
  simp only [jac, Curve.coord, F.side_emb, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; field_simp
theorem l_pt (σ k) : F.l σ (𝔈.pt s (F.repr k)) = embIn ℂ_[p] σ k * 𝔈.q (side σ) (𝔈.ξ s) := by
  rw [← F.sum_embIn_repr, Finset.sum_mul]; simp only [Model.l, Curve.pt, 𝔈.q_smul, mul_assoc]
theorem exists_emb {σ} (h : side σ = s) : ∃ i, F.emb (s, i) = σ := by
  obtain ⟨⟨t, i⟩, rfl⟩ := F.emb.surjective σ
  exact ⟨i, by rw [← h, F.side_emb]⟩

theorem isZeros_l : (EntryDisc F).IsZeros (fun i => F.l (F.emb (s, i))) fun k : K => 𝔈.pt s (F.repr k) := by
  have z : (EntryDisc F).IsZeros (fun i => F.l (F.emb (s, i))) (𝔈.pt s) := by
    convert LocalModelProperties.isZeros_lin (𝔈.isZeros s) (det_jac F s) with i
    ext x; simp [l_eq]
  let e := F.repr.toContinuousLinearEquiv.toHomeomorph
  exact ⟨z.mem, fun i _ => z.zero i _, z.inj.comp F.repr.injective, fun i b => (z.cont i b).comp e.continuous,
    fun ρ h => e.isCompact_preimage.2 (z.proper ρ h), fun ρ h U a b => F.repr.surjective.exists.1 (z.near ρ h U a b)⟩

abbrev IsEntryTube (Ψ : Kˣ → ℂ_[p]) (g : Pt p (Hol (EntryDisc F)) → ℂ_[p]) : Prop :=
  IsTube (spec (EntryDisc F)) (fun i => lA F (F.emb (s, i))) (cpt (EntryDisc F) ∘ fun k : K => 𝔈.pt s (F.repr k)) (ext0 Ψ) g

theorem exists_circ {Ψ : Kˣ → ℂ_[p]} (h : IsCc Ψ) :
    ∃ g, IsEntryTube F s Ψ g ∧ ∀ r, AlexanderSpanierDeRhamCochain.circ F s Ψ r = AlexanderSpanierDeRhamCochain.step g * AlexanderSpanierDeRhamCochain.prod fun i => AlexanderSpanierDeRhamCochain.radialCocycle r (lA F (F.emb (s, i))) := by
  have c := h.compact.image Units.continuous_val
  have := FiniteDimensional.complete ℚ_[p] K
  have k := LocalModelProperties.isCc_extend (Units.isOpenEmbedding_val (R := K)) h.smooth (fun _ => image_eq_zero_of_notMem_tsupport) c.isClosed c
  exact ⟨_, Classical.epsilon_spec (exists_isTube (isZeros_l F s) k.1 k.2), fun _ => rfl⟩

theorem eval_matrixEntry_point (σ m) (i j : Fin N) : Hol.ev _ (F.pt s m) (lY F N σ i j) = embIn ℂ_[p] σ (m i j) * 𝔈.q (side σ) (𝔈.ξ s) := by
  rw [lY, Matrix.of_apply, ev_entry, eval_lA]; exact l_pt F s σ (m i j)

theorem det_pt {σ} (h : side σ ≠ s) (m : GL (Fin N) K) : cpt _ (F.pt s m.1) (lY F N σ).det ≠ 0 := by
  have : (Hol.ev _ (F.pt s m.1)).mapMatrix (lY F N σ) = 𝔈.q (side σ) (𝔈.ξ s) • LocalModelProperties.at' σ m :=
    Matrix.ext fun i j => (eval_matrixEntry_point F s σ _ i j).trans (mul_comm _ _)
  rw [cpt, Pt.of_apply, AlgHom.map_det, this, Matrix.det_smul, norm_ne_zero_iff]
  exact mul_ne_zero (pow_ne_zero _ (mt (𝔈.q_ξ_eq_zero _ _).1 h)) (LocalModelProperties.det_at_ne σ m)

theorem mem_range_point_of_coord_eq_zero {x} (hx : x ∈ spec (MatrixDisc F N)) (z : ∀ i, x (zY N F s i) = 0) : x ∈ range (cpt (MatrixDisc F N) ∘ F.pt s) := by
  refine (zeros_eq (F.isZeros s)).le ⟨hx, fun i => ?_⟩
  rw [← mul_zero ‖𝔈.per s s‖, ← z i, ← x.smul]
  refine congrArg x (Hol.ext fun y => (Hol.ev_mk (F.coord_mem s _ _ _) y).trans ?_)
  simp [zY, lY, Model.coord]

variable (N) in
abbrev Up : Type := {i : F.Idx N // i.2.1 < i.2.2}
variable (N) in
def prU : Hol (𝔈.disc (Up N F)) →ₐ[ℂ_[p]] Hol (MatrixDisc F N) := Hol.pull _ _ fun x i => x i.1
theorem isMor_upperProj : (MatrixDisc F N).IsMor (𝔈.disc (Up N F)) ⊤ fun x i => x i.1 := fun i => Disc.T_mem (D := MatrixDisc F N) i.1
@[simp] theorem eval_upperProj (x f) : Hol.ev _ x (prU N F f) = Hol.ev _ (fun i => x i.1) f := Hol.ev_pull (isMor_upperProj F) x f
theorem mapsTo_upperProj : MapsTo (Pt.comap (prU N F)) (spec _) (spec _) := Hol.mapsTo_pull (isMor_upperProj F)

theorem bounded {ι X : Type} [Fintype ι] {D : Disc p ι X} {A} (h : A ⊆ spec D) (c : IsCompact A) :
    ∀ᶠ ρ in 𝓝 1, ∀ x ∈ A, ∀ i, x (Hol.coord D i 1) < ρ := c.eventually_forall_of_forall_eventually fun x hx => eventually_all.2 fun i => by
  obtain ⟨ρ, hρ, m⟩ := mem_iUnion₂.1 (h hx)
  exact (isOpen_lt ((Pt.continuous_val _).comp continuous_snd) continuous_fst).mem_nhds ((((mem_ball_iff D hρ).1 m).2 i).trans_lt hρ.2)

theorem closed_tri : IsClosed (Tri F N) := by
  simp only [Tri, setOf_forall]; exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (Pt.continuous_val _) continuous_const

variable {F}
theorem compact_tri {A : Fin N → Set _} (hA : ∀ k, A k ⊆ spec (EntryDisc F)) (cA : ∀ k, IsCompact (A k)) {B} (hB : B ⊆ spec (𝔈.disc (Up N F))) (cB : IsCompact B) :
    IsCompact {x ∈ spec _ ∩ Tri F N | (∀ k, x.comap (entry F k k) ∈ A k) ∧ x.comap (prU N F) ∈ B} := by
  obtain ⟨ρ, ρ1, a, b, ρ0⟩ := ((eventually_all.2 fun k => bounded (hA k) (cA k)).and ((bounded hB cB).and (lt_mem_nhds one_pos))).exists_lt
  convert ((isCompact_ball _ ρ1).inter_right (closed_tri F)).inter_right ((isClosed_iInter fun k => (cA k).isClosed.preimage (Pt.continuous_comap (entry F k k))).inter
    (cB.isClosed.preimage (Pt.continuous_comap (prU N F))))
  ext x
  simp only [mem_inter_iff, mem_iInter, mem_ball_iff _ ⟨ρ0, ρ1⟩]
  refine ⟨fun h => ⟨⟨⟨h.1.1, fun ⟨e, i, j⟩ => ?_⟩, h.1.2⟩, h.2⟩, fun h => ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩⟩
  obtain l | rfl | l := lt_trichotomy i j
  · rw [← PerfectoidCovers.pull_coord (isMor_upperProj F) (i := (e, i, j)) (k := ⟨(e, i, j), l⟩) fun _ => rfl]; exact (b _ h.2.2 _).le
  · simpa using (a i _ (h.2.1 i) e).le
  · exact (h.1.2 (e, i, j) l).trans_le ρ0.le

variable {x : Pt p (Hol (MatrixDisc F N))}
theorem lower_zero (h : x ∈ spec _ ∩ Tri F N) {i j : Fin N} (l : j < i) {f} (f0 : Hol.ev _ 0 f = 0) : x (entry F i j f) = 0 := by
  have : x.ev.comp (entry F i j) = (Algebra.ofId _ _).comp (Hol.ev _ 0) := by
    refine BerkovichPoints.hom_ext ?_ ?_ fun b a => ?_
    · rw [← Pt.comap_of, x.of_ev]; exact mapsTo_entry i j h.1
    · convert cpt_mem (EntryDisc F) 0; ext; simp [cpt]
    rw [← BerkovichPoints.coords_apply, ← BerkovichPoints.coords_apply]
    obtain rfl | a0 := eq_or_ne a 0
    · simp only [AddChar.map_zero_eq_one]
    have z (t : AddChar (PInvertedNaturals p) x.H) (e : t 1 = 0) : t a = 0 := by rw [← norm_eq_zero, BerkovichPoints.norm_char, e]; simp [a0]
    rw [z, z]
    · simpa using show (EntryDisc F).T 0 b 1 = 0 from LocalModelAction.T_zero 𝔈 one_ne_zero
    · simpa [x.ev_eq_zero] using h.2 (b, i, j) l
  exact x.ev_eq_zero.1 ((AlgHom.congr_fun this f).trans (by simp [f0]))

theorem apply_lY_eq_zero_of_lt (h : x ∈ spec _ ∩ Tri F N) {i j : Fin N} (l : j < i) (σ) : x (lY F N σ i j) = 0 := lower_zero h l (by simp [Model.l])

theorem det_ne_iff (h : x ∈ spec _ ∩ Tri F N) (σ) : x (lY F N σ).det ≠ 0 ↔ ∀ k, x (lY F N σ k k) ≠ 0 := by
  rw [Ne, ← x.ev_eq_zero, AlgHom.map_det, Matrix.det_of_upperTriangular (M := x.ev.mapMatrix (lY F N σ)) fun i j l => x.ev_eq_zero.2 (apply_lY_eq_zero_of_lt h l σ)]
  simp [Finset.prod_eq_zero_iff, x.ev_eq_zero]

variable (F)
def ent (i : Up N F) : (Up N F → Q2 p) →ₗ[ℚ_[p]] K := F.repr.symm.toLinearMap ∘ₗ .funLeft _ _ fun b => ⟨(b, i.1.2), i.2⟩

variable (N) in
def lat : AddSubgroup (Up N F → Q2 p) := ⨅ i, (IsUltrametricDist.closedBall_openAddSubgroup K one_pos).toAddSubgroup.comap (ent F i).toAddMonoidHom
theorem mem_lat {v} : v ∈ lat N F ↔ ∀ i, ‖ent F i v‖ ≤ 1 := AddSubgroup.mem_iInf.trans (forall_congr' fun _ => mem_closedBall_zero_iff)
theorem isOpen_lat : IsOpen (lat N F : Set (Up N F → Q2 p)) := by
  rw [lat, AddSubgroup.coe_iInf]
  exact isOpen_iInter_of_finite fun i => (IsUltrametricDist.closedBall_openAddSubgroup K one_pos).isOpen.preimage (ent F i).continuous_of_finiteDimensional
theorem isCompact_lat : IsCompact (lat N F : Set (Up N F → Q2 p)) := by
  have := FiniteDimensional.proper ℚ_[p] K
  refine (isCompact_univ_pi fun i : Up N F => (isCompact_closedBall (0 : K) 1).image
    ((continuous_apply i.1.1).comp F.repr.toLinearMap.continuous_of_finiteDimensional)).of_isClosed_subset (AddSubgroup.isClosed_of_isOpen _ (isOpen_lat F))
    fun v h i _ => ⟨ent F i v, mem_closedBall_zero_iff.2 ((mem_lat F).1 h i), by simp [ent]⟩

theorem extendZero_triangular_eq_prod {Φ : GL (Fin N) K → ℂ_[p]} {Ψ : Fin N → Kˣ → ℂ_[p]} (h : ∀ b : GL (Fin N) K, b.1.BlockTriangular id →
      Φ b = indicator {b : GL (Fin N) K | ∀ i j, i < j → ‖b i j‖ ≤ 1} (fun b => ∏ k, ext0 (Ψ k) (b k k)) b) {m} (hm : cpt _ (F.pt s m) ∈ Tri F N) :
    ext0 Φ m = (∏ k, ext0 (Ψ k) (m k k)) * (lat N F : Set (Up N F → Q2 p)).indicator 1 fun i => F.vec m i.1 := by
  classical
  have t : m.BlockTriangular id := fun i j l => by
    simpa [cpt, eval_matrixEntry_point, 𝔈.q_ξ_eq_zero] using apply_lY_eq_zero_of_lt (i := i) (j := j) ⟨cpt_mem .., hm⟩ l (F.emb (!s, 0))
  have e (i : Up N F) : ent F i (fun i => F.vec m i.1) = m i.1.2.1 i.1.2.2 := F.repr.symm_apply_apply (m i.1.2.1 i.1.2.2)
  by_cases u : IsUnit m
  · obtain ⟨b, rfl⟩ := u
    rw [LocalModelProperties.extendByZeroFromUnits_val, h b t, indicator_apply, indicator_apply]
    simp [mem_lat, e]; congr
  · rw [LocalModelProperties.extendByZeroFromUnits_of_not_isUnit _ u]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular t, IsUnit.prod_univ_iff] at u
    obtain ⟨k, u⟩ := not_forall.1 u
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by exact LocalModelProperties.extendByZeroFromUnits_of_not_isUnit _ u), zero_mul]
end ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass.Tr
