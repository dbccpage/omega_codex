import Gln.GaussianModel.AllRanks.Chart.Heights
import Gln.GaussianModel.AllRanks.TestFunctions.LocalComponents

noncomputable section
namespace Grand.Tube
open 𝔸 AtomicBall
open Matrix hiding vec single

variable {n j M ℓ : ℕ} [NeZero M] {I : Type} [Fintype I] {A : I → Matrix (Fin n) (Fin n) ℤ} {c : Chain n} {K R t : ℝ}

structure Multiplies (A : I → Matrix (Fin n) (Fin n) ℤ) (K : ℝ) (c : Chain n) : Prop where
  one_le : 1 ≤ K
  card_le : Fintype.card I ≤ K
  norm (i x) : (ofInt (A i) *ᵥ x) ⬝ᵥ (ofInt (A i) *ᵥ x) ≤ K * (x ⬝ᵥ x)
  core (i) {x y} : vec x y ∈ c.core → vec (.toLp 2 (ofInt (A i) *ᵥ x)) ((A i).map Int.cast *ᵥ y) ∈ c.core
  sharp (i) {M} [NeZero M] {t x y} : c.z = 0 → t ∈ c.times M → vec x y ∈ c.group M t → vec (.toLp 2 (ofInt (A i) *ᵥ x)) ((A i).map Int.cast *ᵥ y) ∈ c.group M t
  blurred : 0 < c.z → ∃ j, ∃ b : BlurredBall n j, c.IsSmoothedChain b ∧ (∀ i ξ, quad b.q' (ξ ᵥ* ofInt (A i)) ≤ K * quad b.q' ξ) ∧
    ∀ i (u : Fin j → ℤ), ∃ v : Fin j → ℤ, b.fin (v ·) = (A i).map Int.cast *ᵥ b.fin (u ·) ∧ ∀ a, quad (b.flow a).Q (pt v) ≤ K * quad (b.flow a).Q (pt u)

namespace Multiplies

theorem ev_of_isLocal {p : ℕ} [Fact ℓ.Prime] {w : Fin n → 𝔸f} (l : Chain.IsLocal p w) (hp : p.Prime) (ne : ℓ ≠ p) (i) : ev ℓ (w i) = 0 := by
  simpa [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hp).2 ne)] using (((continuous_ev ℓ).tendsto _).comp (tendsto_pi_nhds.1 l i)).norm

theorem mulVec_mem (B : Matrix (Fin n) (Fin n) ℤ) {y : Fin n → 𝔸f} {d : ℚ} (h : y ∈ lattice (Fin n) d) : B.map Int.cast *ᵥ y ∈ lattice (Fin n) d :=
  Chain.integral_mulVec_mem (B.map Int.cast) h

theorem exists_graph (h : Multiplies A K c) (m : t ∈ c.times M) : ∃ j, ∃ (f : FramedBall n (.sym M) j) (H : AddSubgroup ((Fin j → ℤ) × (Fin n → 𝔸f))),
    f.ball = c.ball _ t ∧ (∀ ξ, (0, ξ) ∈ H → Chain.IsLocal c.leg ξ) ∧ (∀ u : f.Atom, ∃ ξ, (Window.sym M).InCell ξ (f.addr u).2 ∧ (u.1, ξ) ∈ H) ∧
    ∀ i, ∀ p ∈ H, ∃ u, (u, (A i).map Int.cast *ᵥ p.2) ∈ H ∧ quad f.Q (pt u) ≤ K * quad f.Q (pt p.1) := by
  rcases c.z_nonneg.eq_or_lt' with s | s
  · obtain ⟨j, f, e⟩ := (c.ball (.sym M) t).exists_frame
    have pts : f.addr.range = c.atoms (.sym M) t := by rw [← c.points_ball (.sym M) s m, ← e, points_ball]
    have o := (isSharp_ball f).1 (e ▸ isSharp_of_z s _ t)
    have q (u : f.Atom) : quad f.Q (pt u.1) = M ^ 2 * ((f.addr u).1 ⬝ᵥ (f.addr u).1) := by
      have := NeZero.ne (M : ℝ)
      rw [show pt u.1 = (M : ℝ) • f.coord u by ext; simp; field_simp, quad_smul_vec, BallForms.Q, o.1, o.2, quad_form_sharp]; rfl
    let φ : (Fin j → ℤ) × (Fin n → 𝔸f) →+ Fin n → 𝔸 := .mk' (fun p => vec (f.addr (AddMonoidHom.inl _ _ p.1)).1 p.2) fun p q => by
      rw [Prod.fst_add, map_add, map_add]; rfl
    refine ⟨j, f, (lattice (Fin n) (M : ℚ)⁻¹).comap (.snd ..) ⊓ (c.group M t).comap φ, e, fun ξ k => ?_, fun u => ?_, fun i p k => ?_⟩
    · exact c.isLocal_of_mem_group M s m k.2 (congrArg Prod.fst f.addr.map_zero)
    · exact (pts.le ⟨u, rfl⟩).imp fun ξ k => ⟨k.1, k.1.mem, k.2⟩
    obtain ⟨a, b⟩ := (Window.exists_inCell (N := .sym M)).2 (mulVec_mem (A i) k.1)
    have g := h.sharp i s m k.2
    obtain ⟨u, e⟩ := pts.ge (show (_, a) ∈ c.atoms (.sym M) t from ⟨_, b, g⟩)
    refine ⟨u.1, ⟨b.mem, show vec (f.addr u).1 _ ∈ c.group M t from e ▸ g⟩, ?_⟩
    rw [q u, q (p.1, 0), e, mul_left_comm]; gcongr; exact h.norm i _
  obtain ⟨j, b, k, -, g⟩ := h.blurred s
  let φ : (Fin j → ℤ) →+ Fin n → 𝔸f := .mk' (fun u => (M : ℚ)⁻¹ • b.fin (u ·)) fun u v => by rw [← smul_add, ← map_add]; congr; ext; simp
  refine ⟨j, (b.flow (t / c.z)).frame _, φ.graph, (k.ball_eq ..).symm, fun ξ (e : φ 0 = ξ) => ?_, fun u => ⟨φ u.1, ?_, rfl⟩,
    fun i p (e : φ p.1 = p.2) => (g i p.1).imp fun v w => ⟨show φ v = _ from ?_, w.2 _⟩⟩
  · simp [← e, Chain.IsLocal]
  · convert (b.flow (t / c.z)).inCell_ratCoord u; exact (b.fin.map_smul ..).symm
  · rw [← e]; exact (congrArg _ w.1).trans (mulVec_smul ..).symm

theorem exists_normal [Fact ℓ.Prime] (h : Multiplies A K c) (m : t ∈ c.times M) (ne : ℓ ≠ c.leg) (thin : ¬(c.ball (.sym M) t).Spans (K * R)) :
    ∃ j, ∃ f : FramedBall n (.sym M) j, f.ball = c.ball _ t ∧ ∃ w : Fin n → 𝔸f, (∃ i, ev ℓ (w i) ≠ 0) ∧
    ∀ u : f.Atom, quad f.Q (pt u.1) ≤ R → ∃ ξ, (Window.sym M).InCell ξ (f.addr u).2 ∧ ∀ i, ev ℓ (ξ ⬝ᵥ (A i)ᵀ.map Int.cast *ᵥ w) = 0 := by
  obtain ⟨j, f, H, e, ker, lift, mul⟩ := h.exists_graph m
  let v (p : {p // p ∈ H ∧ quad f.Q (pt p.1) ≤ K * R}) (i) := ev ℓ (p.1.2 i)
  have top : Submodule.span ℚ_[ℓ] (Set.range v) ≠ ⊤ := fun top => by
    obtain ⟨J, s, -, sp, ind⟩ := exists_linearIndependent' ℚ_[ℓ] v
    have σ := (Pi.basisFun ℚ_[ℓ] (Fin n)).indexEquiv (.mk ind (sp.trans top).ge)
    have i : ∀ t, (of fun k i => (s (σ i)).1.1 k) *ᵥ t = 0 → t = 0 := fun t o => funext fun i => Int.cast_eq_zero.1 <|
      Fintype.linearIndependent_iff.1 (ind.comp σ σ.injective) (fun i => t i) (funext fun k => by
        have := ev_of_isLocal (ker (∑ i, t i • (s (σ i)).1.2) (by
          convert H.sum_mem (t := .univ) fun i _ => H.zsmul_mem (s (σ i)).2.1 (t i) using 1
          rw [← o]; ext k : 2 <;> simp [Prod.fst_sum, Prod.snd_sum, mulVec, dotProduct, mul_comm])) c.leg_prime ne k
        simpa [v] using this) i
    obtain rfl := f.rank_le.antisymm (Tube.Embeds.rank_le (Q := 0) (Q' := 0) (κ := 0) ⟨_, i, by simp⟩)
    exact thin (e ▸ spans_ball.2 ⟨_, det_ne_zero_iff.2 i, fun i => (s (σ i)).2.2⟩)
  obtain ⟨φ, z, k⟩ := Submodule.exists_le_ker_of_lt_top _ top.lt_top
  obtain ⟨w, rfl⟩ := (dotProductEquiv ℚ_[ℓ] (Fin n)).surjective φ
  refine ⟨j, f, e, fun i => single ℓ (w i), by simpa [funext_iff] using ne_zero_of_map z, fun u l => (lift u).imp fun ξ => .imp_right fun m i => ?_⟩
  obtain ⟨u', a, b⟩ := mul i _ m
  have : v ⟨_, a, b.trans (mul_le_mul_of_nonneg_left l (zero_le_one.trans h.one_le))⟩ ⬝ᵥ w = 0 := (dotProduct_comm ..).trans (k (Submodule.subset_span ⟨_, rfl⟩))
  rw [dotProduct_mulVec, transpose_map, vecMul_transpose, ← this]; simp [dotProduct, v]

theorem exists_projection {G : Type} [AddCommGroup G] {Q : Matrix (Fin j) (Fin j) ℝ} (p : Q.PosSemidef) {u : I → Fin j → ℤ} (o : 0 ≤ R)
    (l : ∀ i, quad Q (pt (u i)) ≤ R) (χ : (Fin j → ℤ) →+ G) (h : ∀ x, quad Q (pt x) ≤ Fintype.card I ^ 2 * R → χ x = 0) :
    ∃ P : Matrix (Fin j) (Fin j) ℤ, (∀ i, P *ᵥ u i = u i) ∧ ∀ x, χ (P *ᵥ x) = 0 := by
  classical
  let W := Submodule.span ℝ (Set.range fun i => pt (u i))
  let π := (AddMonoidHom.mk' (fun x : Fin j → ℤ => W.mkQ (pt x)) fun _ _ => by rw [pt_add, map_add]).toIntLinearMap
  have := IsAddTorsionFree.of_isTorsionFree ℝ ((Fin j → ℝ) ⧸ W)
  obtain ⟨s, e⟩ := π.rangeRestrict.exists_rightInverse_of_surjective π.range_rangeRestrict
  have ker (x) : π.rangeRestrict x = 0 ↔ pt x ∈ W := Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero W)
  refine ⟨(LinearMap.id - s ∘ₗ π.rangeRestrict).toMatrix', fun i => ?_, fun x => ?_⟩ <;> rw [LinearMap.toMatrix'_mulVec]
  · simp [(ker _).2 (Submodule.subset_span ⟨i, rfl⟩)]
  have m := (ker ((LinearMap.id - s ∘ₗ π.rangeRestrict : _ →ₗ[ℤ] _) x)).1 ((π.rangeRestrict.map_sub x _).trans (sub_eq_zero.2 congr($e.symm (π.rangeRestrict x))))
  generalize (LinearMap.id - s ∘ₗ π.rangeRestrict : _ →ₗ[ℤ] _) x = y at m
  obtain ⟨a, m⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 m
  have z (i) : χ (u i) = 0 := h _ ((l i).trans (le_mul_of_one_le_left o (one_le_pow₀ (Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨i⟩)))))
  refine .trans (by simp only [map_sub, map_sum, map_zsmul, z, smul_zero, Finset.sum_const_zero, sub_zero]) (h (y - ∑ i, ⌊a i⌋ • u i) ?_)
  let g : Matrix (Fin j) I ℝ := of fun k i => u i k
  have : pt (y - ∑ i, ⌊a i⌋ • u i) = g *ᵥ fun i => Int.fract (a i) := by
    rw [pt_sub, ← m]; ext k; simp [g, mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul, mul_comm (u _ k : ℝ)]
  rw [this, ← quad_conj]
  refine (quad_le_of_diag (R := R) (by simpa using p.conjTranspose_mul_mul_same g) (fun i => by rw [← quad_single (gᵀ * Q * g), quad_conj, mulVec_single_one]; exact l i) _).trans ?_
  grw [dotProduct, Finset.sum_le_card_nsmul _ _ 1 fun i _ => (mul_le_of_le_one_left (Int.fract_nonneg _) (Int.fract_lt_one _).le).trans (Int.fract_lt_one _).le]
  apply le_of_eq; simp; ring

theorem exists_oscillating (b : BlurredBall n j) {Q : Matrix (Fin j) (Fin j) ℝ} (p : Q.PosSemidef) {u : I → Fin j → ℤ} (o : 0 ≤ R) (l : ∀ i, quad Q (pt (u i)) ≤ R)
    {N : Window} {y : N.Cell n} (h : ∀ ξ, N.InCell ξ y → ∃ i, ξ ⬝ᵥ b.fin (u i ·) ≠ 0) :
    ∃ v, quad Q (pt v) ≤ Fintype.card I ^ 2 * R ∧ y ⬝ᵥ b.gf.map N.residue *ᵥ (fun i => (v i : ZMod N.size)) ≠ 0 := by
  by_contra! z
  obtain ⟨P, fix, z⟩ := exists_projection p o l (.mk' (fun v => y ⬝ᵥ b.gf.map N.residue *ᵥ fun i => (v i : ZMod N.size)) fun v w => by
    rw [← dotProduct_add, ← mulVec_add]; congr; ext; simp) z
  obtain ⟨H, e⟩ := b.primitive
  obtain ⟨Y, rfl⟩ : ∃ Y : Fin n → Zhat, y = N.residue ∘ Y := ⟨fun i => ((y i).cast : ℤ), funext fun _ => ((map_intCast ..).trans (ZMod.intCast_zmod_cast _)).symm⟩
  have r (k) : N.residue ((Y ᵥ* b.gf ᵥ* P.map Int.cast) k) = 0 := by
    refine .trans ?_ (z (Pi.single k 1))
    rw [mulVec_single_one, AddMonoidHom.mk'_apply, dotProduct_mulVec]; simp [vecMul, dotProduct, -vecMul_vecMul]
  obtain ⟨i, w⟩ := h _ (by convert N.inCell_residue (Y - Y ᵥ* b.gf ᵥ* P.map Int.cast ᵥ* H); rw [Pi.sub_apply, map_sub, RingHom.map_vecMul, show _ ∘ (_ ᵥ* _) = 0 from funext r]; simp)
  have f : P.map Int.cast *ᵥ (fun k => (u i k : Zhat)) = fun k => (u i k : Zhat) := by rw [← FramedBall.cast_mulVec, fix]
  have : (Y - Y ᵥ* b.gf ᵥ* P.map Int.cast ᵥ* H) ⬝ᵥ b.gf *ᵥ (fun k => (u i k : Zhat)) = 0 := by
    rw [sub_dotProduct, ← dotProduct_mulVec, mulVec_mulVec, e, one_mulVec, ← dotProduct_mulVec, f, ← dotProduct_mulVec, sub_self]
  generalize Y - _ = X at w this
  refine w ((smul_dotProduct ..).trans (smul_eq_zero_of_right _ (.trans ?_ (congrArg Subtype.val this))))
  simp [BlurredBall.fin_apply, dotProduct, mulVec]

end Multiplies
end Grand.Tube
