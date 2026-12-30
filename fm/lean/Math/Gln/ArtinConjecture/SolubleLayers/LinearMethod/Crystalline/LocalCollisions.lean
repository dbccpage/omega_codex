import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.Characters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.LocalCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TateAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.Tori
open Filter Topology
namespace ArtinSoluble.L.Crys.LocalHartogs
open Chars CrystallineBlocks
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] {χ χ₀ : S.X} {b : S.β}

open Chars.Tate in
theorem extend {P : BallNeighbourhood χ₀} {Y : Set S.X} {f : S.X → C} (hY : ∀ᶠ χ in P.ballZariskiNhds, χ ∉ Y → χ.comp (onUnits (S.π S.v)) = χ₀.comp (onUnits (S.π S.v)))
    (k : ∀ᶠ χ in P.ballZariskiNhds, χ ∈ Y → ∃ g : S.X → C, Approx P.U g ∧ g χ ≠ 0 ∧ Approx P.U fun ψ => g ψ * f ψ) : P.RegOn Y f := by
  have : IsRad C P.r := ⟨P.pos, P.lt, P.rat⟩
  have := S.charZero
  obtain ⟨u, v, u0, rp, van⟩ : ∃ u v : tateAlg P.U, u ≠ 0 ∧ IsRelPrime u v ∧
      ∀ χ : P.U, χ.1.comp (onUnits (S.π S.v)) = χ₀.comp (onUnits (S.π S.v)) → pt χ u = 0 ∧ pt χ v = 0 := by
    classical
    obtain ⟨σ, τ, ne⟩ := Fintype.exists_pair_of_one_lt_card (α := Emb p (S.K S.v)) (by rw [AlgHom.card, S.degree]; have := S.two_le S.v; omega)
    have : ∀ σ, ∃ c : S.G →₀ C, ∀ χ, logForm c χ = S.w S.v σ χ := fun σ =>
      (exists_logForm_wt C univ_mem σ).elim fun c e => ⟨_, fun χ => ((e.2 _).trans (logForm_comp c χ (onUnits (S.π S.v)))).symm⟩
    choose c hc using this
    obtain ⟨δ, hδ⟩ := exists_wt_eq (Pi.single σ (2⁻¹ : C))
    obtain ⟨η, e⟩ := Blk.Red.exists_int (C := C) (full S) (Pi.mulSingle S.v δ)
    have e : ∀ ρ, ∃ k : ℤ, wt δ ρ + S.w S.v ρ η = k := fun ρ => (e S.v ρ).imp fun k e => by
      rw [Pi.mulSingle_eq_same, Blk.twist, wt_mul] at e; exact e
    choose k e using e
    have l : ∀ ρ, logForm (c ρ) (η * S.eps ^ (-k τ)) = k ρ - k τ - wt δ ρ := fun ρ => by
      rw [logForm_mul p, logForm_zpow p, hc, hc, S.w_eps, ← e ρ]; push_cast; ring
    have n := (l σ).trans_ne (c := 0) fun z => by
      rw [hδ, Pi.single_eq_same] at z
      have : 2 * (k σ - k τ) = 1 := Int.cast_injective (α := C) (by push_cast; linear_combination 2 * z)
      omega
    refine ⟨_, _, (squarefree_form n _).ne_zero, isRelPrime_form (r := P.r) n ((l τ).trans (by simp [hδ, ne]))
      (((hc τ _).trans (S.w_eps _ _)).trans_ne one_ne_zero) (S.w S.v σ χ₀) (S.w S.v τ χ₀), fun χ e => ?_⟩
    simp only [pt_form, hc, Site.w, e, sub_self, and_self]
  obtain ⟨h, ah, h0, H⟩ := hY.and k
  let I : Ideal (tateAlg P.U) :=
    { carrier := {g | ∃ a, ∀ z, pt z a = pt z g * f z}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, fun z => by simp only [map_add, h, k, add_mul]⟩
      smul_mem' := fun c _ ⟨a, h⟩ => ⟨c * a, fun z => by simp only [smul_eq_mul, map_mul, h, mul_assoc]⟩ }
  have null : ∀ (P : BallNeighbourhood χ₀) (I : Ideal (tateAlg P.U)) f, (∀ χ, (∀ a ∈ I, pt χ a = 0) → pt χ f = 0) → f ∈ I.radical := by
    rintro ⟨_, a, b, _, _, ϖ, rfl⟩ I f; exact tateAlg.mem_radical (p := p) (norm_pos_iff.1 a) b
  have rad : ∀ u, (∀ χ : P.U, χ.1.comp (onUnits (S.π S.v)) = χ₀.comp (onUnits (S.π S.v)) → pt χ u = 0) → res ah * u ∈ I.radical := fun u e =>
    null P _ _ fun χ z => (map_mul ..).trans (mul_eq_zero_of_ne_zero_imp_eq_zero fun n => e χ ((H χ χ.2 n).1 fun m =>
      let ⟨_, a, b, c⟩ := (H χ χ.2 n).2 m; b (z (res a) ⟨res c, fun _ => rfl⟩)))
  obtain ⟨n, ⟨a, ha⟩, b, hb⟩ : ∃ n : ℕ, (res ah * u) ^ n ∈ I ∧ (res ah * v) ^ n ∈ I :=
    let ⟨n, a⟩ := rad u fun χ e => (van χ e).1; let ⟨m, b⟩ := rad v fun χ e => (van χ e).2
    ⟨n + m, I.pow_mem_of_pow_mem a (by omega), I.pow_mem_of_pow_mem b (by omega)⟩
  have ext : ∀ {a b : tateAlg P.U}, (∀ z, pt z a = pt z b) → a = b := fun h => Subtype.ext (funext h)
  obtain ⟨q, rfl⟩ : u ^ n ∣ a := (rp.pow (n := n)).dvd_of_dvd_mul_left ⟨b, ext fun z => by simp only [map_mul, map_pow, ha, hb]; ring⟩
  obtain ⟨q, aq, rfl⟩ := exists_res P.aff q
  have pw : ∀ n : ℕ, P.Reg (h · ^ n) := Nat.rec (by simpa using .const _) fun n a => by simpa only [pow_succ] using a.mul (.of_approx ah)
  refine ⟨_, ((pw n).inv (pow_ne_zero n h0)).mul (.of_approx aq), h, ah, h0, fun χ m z y => ?_⟩
  obtain ⟨g, a, g0, c⟩ := (H χ m z).2 y
  have : res ah ^ n * res c = res a * res aq := mul_left_cancel₀ (pow_ne_zero n u0) (ext fun z => by
    have := ha z
    simp only [map_mul, map_pow, pt_res] at this ⊢; linear_combination -g z * this)
  have := congrArg (pt ⟨χ, m⟩) this
  simp only [map_mul, map_pow, pt_res] at this
  exact (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero n z)).2 (mul_left_cancel₀ g0 (by linear_combination this))

theorem ev_ne (P : BallNeighbourhood χ₀) {a c : C} {g : S.G} (n : a * (χ₀ g : C) ≠ c) : ∀ᶠ χ : S.X in P.ballZariskiNhds, a * (χ g : C) ≠ c := by
  have h : Hol fun χ : Chars S.G C => (χ g : C) := Hol.apply g
  have r := ((BallNeighbourhood.Reg.const (P := P) a).mul (.of_hol h)).sub (.const c)
  exact (r.ne (sub_ne_zero.2 n)).mono fun _ => sub_ne_zero.1

open Blk

noncomputable abbrev blk (b : S.β) (χ : S.X) := twist (S.δ b) (onUnits (S.π b.1)) χ

theorem avoids_red {η : (S.K b.1)ˣ →ₜ* Aˣ} {κ} : Avoids η κ ↔ ∃ x, IsJet.r (C := C) (η x : A) ≠ algebraMap _ C (κ x) := by
  have := isLocalRing C A
  have l a : IsJet.r (C := C) (algebraMap (PadicAlgCl p) A a) = _ := lin_r p C A a
  simp only [avoids_iff, isUnit_iff C, map_sub, sub_ne_zero, l]

theorem bounded (h : ¬ Off (blk b χ)) : ∃ m ∈ Set.Icc (0 : Emb p (S.K b.1) → ℤ) fun _ => ∑ σ, (S.gap b σ : ℤ) + 1, ∃ t ∈ Set.Iic 1,
    ¬ Avoids (blk b χ) (mono m * absK ^ t) := by
  contrapose! h
  refine off_of fun m t t1 sg => by_contra fun n => n (h m ?_ t t1)
  obtain ⟨ξ, hξ⟩ := S.toral b
  have e := congrArg norm (collide (S.shift b χ) t n).2.symm
  rw [r_gal, Site.ψ₀, hξ, norm_mul, norm_eq_one, norm_eq_one, mul_one, norm_zpow, Pow.norm_p p C,
    zpow_eq_one_iff_right₀ (Pow.inv_p_pos p).le (Pow.inv_p_lt p).ne, Finset.sum_sub_distrib] at e
  have : 0 ≤ ∑ σ, (S.gap b σ : ℤ) := by positivity
  refine forall_and.1 fun σ => show 0 ≤ m σ ∧ m σ ≤ ∑ σ, (S.gap b σ : ℤ) + 1 from ?_
  have := sg σ
  by_cases z : t = 0
  · have := Finset.single_le_sum (f := fun σ => -(m σ - t)) (fun σ _ => by have := sg σ; omega) (Finset.mem_univ σ)
    rw [Finset.sum_neg_distrib] at this; omega
  · have := Finset.single_le_sum (f := fun σ => m σ - t) (fun σ _ => by have := sg σ; omega) (Finset.mem_univ σ); omega

theorem eventually_eq (P : BallNeighbourhood χ₀) (b) : ∀ᶠ χ in P.ballZariskiNhds, ¬ Off (blk b χ) → χ.comp (onUnits (S.π b.1)) = χ₀.comp (onUnits (S.π b.1)) := by
  classical
  have one : ∀ κ, ∀ᶠ χ in P.ballZariskiNhds, ¬ Avoids (blk b χ) κ → χ.comp (onUnits (S.π b.1)) = χ₀.comp (onUnits (S.π b.1)) := fun κ => by
    by_cases a : Avoids (blk b χ₀) κ <;> simp only [avoids_red, twist_apply, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply, not_exists, not_not] at a ⊢
    · obtain ⟨x, n⟩ := a
      exact (ev_ne P n).mono fun χ n e => (n (e x)).elim
    · exact .of_forall fun χ e => DFunLike.ext _ _ fun x => Units.ext (mul_left_cancel₀ ((isUnit_iff C).1 (S.δ b x).isUnit) ((e x).trans (a x).symm))
  filter_upwards [(Set.finite_Icc (0 : Emb p (S.K b.1) → ℤ) fun _ => ∑ σ, (S.gap b σ : ℤ) + 1).eventually_all.2 fun m _ =>
    (Set.finite_Iic 1).eventually_all.2 fun t _ => one (mono m * absK ^ t)] with χ h n
  obtain ⟨m, a, t, c, n⟩ := bounded n
  exact h m a t c n

theorem eventually_coll (h : χ₀ ∈ S.gen ∨ ∃ i, S.Special i χ₀) (P : BallNeighbourhood χ₀) : ∀ᶠ χ in P.ballZariskiNhds, χ ∈ S.clean ∧ ∀ b, ¬ Off (blk b χ) →
    χ.comp (onUnits (S.π S.v)) = χ₀.comp (onUnits (S.π S.v)) ∧ ∃ i, S.Special i χ₀ ∧ b = (S.v, i) := by
  refine (Site.eventually_clean (h.elim (·.1) fun ⟨_, h⟩ => h.clean) P).and (eventually_all.2 fun ⟨u, j⟩ => (eventually_eq P (u, j)).mono fun χ e n => ?_)
  have e := e n
  rw [blk, twist, e] at n
  obtain ⟨i, h⟩ := h.resolve_left fun h => n (off_gen (h.2 _))
  obtain rfl : u = S.v := by_contra fun o => n (off_gen (h.other _ o))
  obtain rfl : j = i := by_contra fun o => n (off_special h o (S.shift (S.v, j) χ₀))
  exact ⟨e, j, h, rfl⟩

theorem rank_jump (c : χ ∈ S.clean) (f : S.Flat b χ) (n : ¬ Off (blk b χ)) : (2 * S.a b.1 + 1 : ℕ) ≤ Module.rank C (S.Z₀ b χ) := by
  obtain ⟨F⟩ := nonempty_frame (S.K b.1) S.odd
  obtain ⟨ξ, hξ⟩ := S.toral b
  obtain ⟨η, s⟩ : ∃ η, Spec _ (blk b χ) η := ⟨_, (hom_r S).spec _⟩
  obtain ⟨γ, g, t⟩ : ∃ γ, IsGal γ (fun g => χ (S.π b.1 g) * S.ψ₀ b g) ∧ Spec (IsJet.r (C := C) (A := A) : A →+* C) (S.gal b χ) γ :=
    ⟨_, ⟨(χ * ξ).comp (S.π b.1), fun g => by simp only [Site.ψ₀, hξ]; rfl, rfl⟩, hom_r S, fun x => (r_gal x).trans (by rw [Site.ψ₀, hξ]; rfl)⟩
  have sh : Shift (S.gap b) η γ := fun x => by rw [← s.eq, ← t.eq, S.shift b χ x, map_mul, lin_r p C A]
  have u := (isUnit_wtPoly f).map (IsJet.r (C := C) (A := A) : A →+* C)
  simp only [wtPoly, map_prod, map_add, map_natCast, ← t.wt_eq (lin_r p C A)] at u
  have a : ∀ {κ}, Avoids η κ → Avoids (blk b χ) κ := fun h => avoids_red.2 ((avoids_iff.1 h).imp fun x u => (s.eq x).trans_ne (sub_ne_zero.1 u.ne_zero))
  have l := LinearMap.rank_le_of_injective _ (F.shift_injective S.odd sh u.isRegular)
  rw [rank_H S.odd, if_neg fun o => n ⟨fun m h => a (o.1 m h), fun m h => a (o.2 m h)⟩, S.degree] at l
  refine l.trans (LinearMap.rank_le_of_surjective (g.cls (S.base b.1)) ((MulAction.surjective₀ (sub_ne_zero.2 fun e => ?_)).forall.2 (g.exists_cls _)))
  exact S.base_ne χ c b ((congrArg IsOfFinOrder e).mpr .one)

theorem red_eq_zero {i} (h : S.Special i χ₀) {P : BallNeighbourhood χ₀} {w} (hw : P.Sec (S.Z (S.v, i)) w) : ∀ᶠ χ in P.ballZariskiNhds, ¬ Off (blk (S.v, i) χ) → red C (w χ) = 0 := by
  obtain ⟨K⟩ := h.exists_coll P
  choose q _ e using fun l => K.regular {l}ᶜ (fun k χ => (if k = l then 1 else -1) * K.α k χ (red C (w χ)))
    (fun k => (BallNeighbourhood.Reg.const _).mul ((K.reg_α k).reg (Site.reg_red hw))) l (by simp) (by
      filter_upwards [K.span, hw.mem] with χ s m _ _
      have := (s _ (Site.red_mem m)).2
      rw [Fintype.sum_eq_add_sum_compl l, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at this
      rw [if_pos rfl, one_mul, mul_comm, this]
      exact Finset.sum_congr rfl fun k m => by rw [if_neg (by simpa using m)]; ring)
  filter_upwards [K.span, hw.mem, eventually_all.2 e, Site.eventually_clean h.clean P, (h.flat (.inl rfl)).eventually P] with χ s m e c f n
  obtain ⟨α, hα⟩ : ∃ α : S.Z₀ (S.v, i) χ →ₗ[C] _ → C, ∀ x k, K.α k χ x.1 = α x k := ⟨.pi fun k => (K.α k χ).domRestrict _, fun _ _ => rfl⟩
  have inj : Function.Injective α := fun x y e => Subtype.ext (by rw [(s _ x.2).1, (s _ y.2).1]; simp only [hα, e])
  have := Module.Finite.of_injective α inj
  have r := rank_jump c f n
  rw [← Module.finrank_eq_rank, Nat.cast_le] at r
  have t : ∀ k, K.t k χ = 0 := fun k => by
    obtain ⟨x, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((LinearMap.finrank_le_finrank_of_injective inj).antisymm (by simpa using r))).1 inj (Pi.single k 1)
    simpa [hα, e, Pi.single_apply] using (s _ x.2).2
  rw [(s _ (Site.red_mem m)).1]
  exact Finset.sum_eq_zero fun l _ => smul_eq_zero_of_left (by simpa [t] using e l) _

end ArtinSoluble.L.Crys.LocalHartogs
