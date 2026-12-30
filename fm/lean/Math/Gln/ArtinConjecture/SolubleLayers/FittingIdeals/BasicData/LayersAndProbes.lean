import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Generators
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.GoodPrimes
namespace ArtinSoluble.R.Setting
variable {p : ℕ} [Fact p.Prime] (D : Setting p) {g h x φ : 𝔾 p} {w : Place p} {S : Set (Place p)}

namespace Layer
variable {D} {L B : D.Layer} {n : ℕ} {Q : Finset D.Probe}
theorem isGalPExt (h : L ≤ B) : IsGalPExt p B.U.toSubgroup L.U := by
  have a : IsGalPExt p D.Kω.toSubgroup L.U := isGalPExt_of_proPKer_le L.U.isOpen L.le_Kω
    (fun g hg => L.conj_mem g (D.setting_le_conjugationFixedField (D.Kω_le_K hg))) L.N_le
  exact ⟨a.isOpen, h, fun g hg => a.conj_mem g (B.le_Kω hg), a.pow_mem.imp fun _ k g hg => k g (B.le_Kω hg)⟩
theorem isPGroup_ker (h : L ≤ B) : IsPGroup p (res h).ker := by
  obtain ⟨n, hn⟩ := (isGalPExt h).pow_mem
  rintro ⟨a, ha⟩
  obtain ⟨g, rfl⟩ := L.toGal_surjective a
  exact ⟨n, Subtype.ext ((map_pow L.toGal _ _).symm.trans (L.toGal_eq_one.2 (hn g (B.toGal_eq_one.1 ha))))⟩
theorem Safe.mono (h : L.Safe) (hle : L ≤ B) : B.Safe := fun g hg => (h g hg).imp fun _ k => ⟨hle k.1, k.2⟩
theorem Abelian.mono (h : L.Abelian) (hle : L ≤ B) : B.Abelian := fun g a k b => hle (h g a k b)
theorem Abelian.inf (h : L.Abelian) (h' : B.Abelian) : (L ⊓ B).Abelian := fun g a k b => ⟨h g a k b, h' g a k b⟩
theorem Abelian.mul_comm (h : L.Abelian) (a b : L.Gal) : a * b = b * a := by
  obtain ⟨a, rfl⟩ := L.toGal_surjective a
  obtain ⟨b, rfl⟩ := L.toGal_surjective b
  have := (L.toGal_eq_one (g := a * b * a⁻¹ * b⁻¹)).2 (h a a.2 b b.2)
  simpa only [map_mul, map_inv, mul_inv_eq_iff_eq_mul, one_mul] using this
theorem Abelian.exists_rot (h : L.Abelian) (a : ZMod p) : ∃ l ∈ L.U, D.rot l = a ∧ eps p l = 1 := by
  obtain ⟨k, hk⟩ := D.p_odd
  have h0 : (2 * k + 1 : ZMod p) = 0 := by exact_mod_cast (congrArg (Nat.cast : ℕ → ZMod p) hk).symm.trans (ZMod.natCast_self p)
  obtain ⟨g, hg, e⟩ := D.rot_surj (k * a)
  have hl := h _ D.σ_mem_K g (D.Kω_le_K hg)
  refine ⟨_, hl, ?_, by simp⟩
  have := D.rot_mul_Kω (L.le_Kω hl) (D.K_le_F (D.Kω_le_K hg))
  rw [inv_mul_cancel_right, D.rot_conj (D.K_le_F D.σ_mem_K) hg, e, D.ω_σ] at this
  push_cast at this
  linear_combination -this - a * h0
theorem Abelian.safe_iff (h : L.Abelian) : L.Safe ↔ ∀ g ∈ D.Kω, ∃ l ∈ L.U, eps p l = eps p g := by
  refine ⟨fun s g hg => (s g hg).imp fun _ k => ⟨k.1, k.2.2⟩, fun s g hg => ?_⟩
  obtain ⟨l, hl, e⟩ := s g hg
  obtain ⟨m, hm, e1, e2⟩ := h.exists_rot (D.rot g - D.rot l)
  exact ⟨m * l, mul_mem hm hl, by simp [D.rot_mul_Kω (L.le_Kω hm) (D.K_le_F (L.le_K hl)), e1], by simp [e, e2]⟩
theorem IsAnticyclotomic₂.safe (h : L.IsAnticyclotomic₂) : L.Safe := h.abelian.safe_iff.2 fun g hg => by
  obtain ⟨n, hn⟩ := (isGalPExt (le_top (a := L))).pow_mem
  exact Aux.mem_of_sq_mem (L.U.toSubgroup.map (eps p).toMonoidHom) (a := eps p g) (D.p_odd.pow (n := n))
    ⟨_, hn g hg, map_pow _ _ _⟩ ⟨_, h.inverts g hg, by simp⟩
theorem IsAnticyclotomic₂.mono (h : L.IsAnticyclotomic₂) (hle : L ≤ B) : B.IsAnticyclotomic₂ := ⟨h.abelian.mono hle, fun g hg => hle (h.inverts g hg)⟩
theorem IsAnticyclotomic₂.inf (h : L.IsAnticyclotomic₂) (h' : B.IsAnticyclotomic₂) : (L ⊓ B).IsAnticyclotomic₂ :=
  ⟨h.abelian.inf h'.abelian, fun g hg => ⟨h.inverts g hg, h'.inverts g hg⟩⟩
theorem IsAnticyclotomic₂.cGal_eq (h : L.IsAnticyclotomic₂) (a : L.Gal) : L.cGal a = a⁻¹ := by
  have key : ∀ g : D.GK, D.c * g * D.c⁻¹ * g ∈ L.U → L.cGal (L.toGal g) = (L.toGal g)⁻¹ := fun g hg => by
    rw [eq_inv_iff_mul_eq_one, cGal_toGal, ← map_mul, toGal_eq_one]; exact hg
  obtain ⟨g, rfl⟩ := L.toGal_surjective a
  rcases Int.units_eq_one_or (D.ω g) with e | e
  · exact key g (h.inverts g (D.mem_Kω.2 ⟨g.2, e⟩))
  · have h1 := key (g * D.σK) (h.inverts _ (D.mem_Kω.2 ⟨(g * D.σK).2, by simp [e]⟩))
    have h2 := key D.σK (L.N_le (by simpa [mul_assoc] using mul_mem D.c_comm_σ D.σ_sq))
    rw [map_mul, map_mul, h2, mul_inv_rev, h.abelian.mul_comm] at h1
    exact mul_left_cancel h1
theorem isAnticyclotomic_top : (⊤ : D.Layer).IsAnticyclotomic₂ :=
  ⟨fun g a k b => D.mem_Kω.2 ⟨mul_mem (D.conj_mem_K (D.K_le_F a) b) (inv_mem b), by
    simp only [map_mul, map_inv, mul_inv_cancel_comm, mul_inv_cancel]⟩,
    fun _ hg => mul_mem (D.conj_mem_Kω D.c_mem_F hg) hg⟩
theorem safe_top : (⊤ : D.Layer).Safe := isAnticyclotomic_top.safe
theorem Clean.anti (h : B.Clean n) (hle : L ≤ B) : L.Clean n := fun w hw =>
  (h w hw).trans (Subgroup.relIndex_dvd_of_le_left _ hle)
theorem IsBottom.inf (h : L.IsBottom n) (h' : B.IsAnticyclotomic₂) : (L ⊓ B).IsBottom n :=
  ⟨h.isAnticyclotomic.inf h', h.clean.anti inf_le_left⟩
theorem IsBottom.hasBottom (h : B.IsBottom n) : B.HasBottom n B := ⟨h, le_rfl, fun _ _ => inf_le_right⟩
theorem HasBottom.inf {L' B' : D.Layer} (h : L.HasBottom n B) (h' : L'.HasBottom n B') :
    (L ⊓ L').HasBottom n (B ⊓ B') :=
  ⟨h.bottom.inf h'.bottom.isAnticyclotomic, inf_le_inf h.le h'.le,
    fun w hw _ hx => ⟨h.unram w hw ⟨hx.1, hx.2.1⟩, h'.unram w hw ⟨hx.1, hx.2.2⟩⟩⟩
theorem Admissible.inf (h : L.Admissible n) (h' : B.Admissible n) : (L ⊓ B).Admissible n :=
  ⟨_, h.choose_spec.inf h'.choose_spec⟩
theorem Splits.mono (h : L.Splits Q) (hle : L ≤ B) : B.Splits Q := ⟨h.distinct, fun q hq _ hx => hle (h.split q hq hx)⟩
theorem Splits.subset {Q' : Finset D.Probe} (h : L.Splits Q) (hle : Q' ⊆ Q) : L.Splits Q' :=
  ⟨fun q a r b => h.distinct q (hle a) r (hle b), fun q a => h.split q (hle a)⟩
theorem Splits.inf (h : L.Splits Q) (h' : B.Splits Q) : (L ⊓ B).Splits Q :=
  ⟨h.distinct, fun q a _ hx => ⟨h.split q a hx, h'.split q a hx⟩⟩
theorem Splits.isReps (h : L.Splits Q) :
    IsReps L.U (primesUnderProbes Q) fun x : L.Places Q => (L.marked x.1 x.2).w := by
  refine ⟨fun x => ⟨x.1, x.1.2, _, (L.lift x.2).2, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨q, hq, g, hg, rfl⟩
    lift g to D.GK using hg
    exact ⟨(⟨q, hq⟩, L.toGal g), _, (L.toGal_eq_one (g := g * (L.lift (L.toGal g))⁻¹)).1 (by
      rw [map_mul, map_inv, toGal_lift, mul_inv_cancel]), by simp [marked, mul_smul]⟩
  · rintro ⟨q, a⟩ ⟨r, b⟩ g hg e
    let k : D.GK := (L.lift b)⁻¹ * ⟨g, L.le_K hg⟩ * L.lift a
    have hk : (k : 𝔾 p) • q.1.w = r.1.w := by
      simp only [marked, Marked.smul_w] at e
      simp [k, mul_smul, e]
    obtain rfl : q = r := Subtype.ext (h.distinct _ q.2 _ r.2 ⟨k, k.2, hk⟩)
    have h1 := L.toGal_eq_one.2 (h.split _ q.2 ⟨Place.mem_D.2 hk, k.2⟩)
    simp only [k, map_mul, map_inv, toGal_lift, (L.toGal_eq_one (g := ⟨g, L.le_K hg⟩)).2 hg, mul_one] at h1
    rw [inv_mul_eq_one.1 h1]
theorem marked_isDeep {q : D.Probe} (h : q.w.Split D.K L.U) (a : L.Gal) : (L.marked q a).IsDeep L.U :=
  have hg := D.setting_le_conjugationFixedField (L.lift a).2
  (q.isDeep.of_split L.le_K h).conj fun x =>
    ⟨fun k => by simpa [mul_assoc] using L.conj_mem _ (inv_mem hg) _ k, L.conj_mem _ hg x⟩
theorem exists_closure (B : D.Layer) {U : Subgroup (𝔾 p)} (h : IsGalPExt p B.U.toSubgroup U)
    (hu : ∀ w ∉ pPlaces p, ¬ D.Good w → w.Unram B.U U) :
    ∃ L : D.Layer, ∀ x, x ∈ L.U ↔ ∀ g ∈ D.Kc, g * x * g⁻¹ ∈ U := by
  obtain ⟨L, hL, hle, hn⟩ := Aux.exists_core D.Kc U h.isOpen
  exact ⟨⟨L, fun _ hx => B.le_Kω (h.le (hle hx)),
    fun x hx => (hL x).2 fun g hg => D.N_le_of_isGalPExt B.N_le h (D.conj_mem_N (D.basicData_Kc_le_F hg) hx), hn,
    fun w a b x hx => (hL x).2 fun g hg => hu (g • w) (by simpa using a) (by rwa [D.good_smul (D.basicData_Kc_le_F hg)])
      ⟨Place.conj_mem_I_smul.2 hx.1, B.conj_mem g hg x (B.unram w a b hx)⟩⟩, hL⟩
end Layer

theorem frob_mem_Kω_of_c_fixes (hx : x ∈ D.Kω) (hD : D.c * x ∈ w.D) (hφ : w.IsFrob D.K φ) : φ ∈ D.Kω := by
  obtain ⟨ψ, hψ⟩ := w.exists_isFrob D.F
  have hy : D.c * x ∈ w.D ⊓ D.F := ⟨hD, mul_mem D.c_mem_F (D.K_le_F (D.Kω_le_K hx))⟩
  have hI : w.I ⊓ D.F ≤ D.Kω := fun _ h => D.K1_le_Kω (D.K1_unram w h)
  have hE : D.Kω.toSubgroup ≤ D.E.E := fun _ h => D.K_le_E (D.Kω_le_K h)
  have h1 : ψ ∉ D.E.E := fun h => D.c_notMem_E
    ((Subgroup.mul_mem_cancel_right _ (hE hx)).1 (hψ.D_le D.E.E.isClosed (hI.trans hE) h hy))
  have h2 := hI (hψ.of_le hφ D.K_le_F)
  generalize w.resDeg D.K / w.resDeg D.F = f at h2
  rcases f.even_or_odd with ⟨k, rfl⟩ | ho
  · exact D.mem_Kω.2 ⟨hφ.mem, by simpa [pow_add] using (D.mem_Kω.1 h2).2⟩
  · exact (h1 (Aux.mem_of_sq_mem D.E.E.toSubgroup ho
      (inv_mem_iff.1 ((D.E.E.toSubgroup.mul_mem_cancel_right (D.K_le_E hφ.mem)).1 (hE h2)))
      (Subgroup.mul_self_mem_of_index_two D.E.index_eq ψ))).elim

namespace Probe
variable {D} (q : D.Probe)
theorem notMem_pPlaces : q.w ∉ pPlaces p := q.isDeep.moving.not_mem_pPlaces
theorem τ_mem_K1 : q.τ ∈ D.K1 := D.K1_unram q.w ⟨q.isDeep.isTau.1.1, D.K_le_F q.τK.2⟩
theorem φ_mem_K1 : q.φ ∈ D.K1 := by
  obtain ⟨n, hn, hD⟩ := q.c_fixes
  have h := D.frob_mem_Kω_of_c_fixes (D.N_le_Kω hn) hD q.isDeep.isFrob
  have hF := D.K_le_F (D.Kω_le_K h)
  have e := D.rot_mul_Kω (D.N_le_Kω q.c_φ) hF
  rw [inv_mul_cancel_right, D.rot_conj D.c_mem_F h, (D.mem_K1.1 (D.N_le_K1 q.c_φ)).2, D.ω_c] at e
  refine Aux.mem_of_sq_mem D.K1.toSubgroup D.p_odd (D.pow_p_mem_K1 h) (D.mem_K1.2 ⟨mul_mem h h, ?_⟩)
  push_cast at e
  rw [D.rot_mul_Kω h hF]; linear_combination -e
theorem split_K1 : q.w.Split D.K D.K1 := q.isDeep.toIsOver.D_le D.K1.isClosed q.τ_mem_K1 q.φ_mem_K1
theorem c_τ : D.c * q.τ * D.c⁻¹ * q.τ ∈ D.N := by
  obtain ⟨n, hn, hD⟩ := q.c_fixes
  have hτ : q.τ ∈ q.w.I := q.isDeep.isTau.1.1
  have he := Place.eps_eq_one_of_mem_I q.notMem_pPlaces hτ
  have h0 : q.w.tame 1 = 0 := by simpa using q.w.tame_mul 1 1
  have h1 : (D.c * n) * q.τ * (D.c * n)⁻¹ * q.τ = 1 :=
    q.isDeep.moving.tame_injOn (mul_mem (Place.conj_mem_I hD hτ) hτ) (one_mem _) (by
      rw [Place.tame_mul, Place.tame_conj _ _ he, h0]; simp [he, D.eps_N hn])
  have h2 := D.conj_mem_N D.c_mem_F (mul_mem (D.conj_mem_N (g := q.τ) (D.K_le_F q.τK.2) hn) (inv_mem hn))
  convert mul_mem h2 (h1 ▸ one_mem D.N : (D.c * n) * q.τ * (D.c * n)⁻¹ * q.τ ∈ D.N) using 1
  group
theorem ξ_neg_φ (j) : D.ξ (-j) q.φ = (D.ξ j q.φ)⁻¹ := by
  have := D.ξ_mul_K1 (D.N_le_K q.c_φ) q.φ_mem_K1 j
  rw [inv_mul_cancel_right, D.ξ_c _ q.φ q.φK.2, D.ξ_N q.c_φ, one_mul] at this
  rw [← this, inv_inv]
@[simp] theorem ξ_zero_φ : D.ξ 0 q.φ = 1 := by
  have := q.ξ_neg_φ 0
  rwa [neg_zero, eq_inv_iff_mul_eq_one, ← pow_two, pow_eq_one_iff_left two_ne_zero] at this
theorem toT_eq_one_of_mem_decomposition (hS : q.w ∉ S) {g : D.GK} (hg : (g : 𝔾 p) ∈ q.w.D) : D.toT S g = 1 :=
  let ⟨_, hn, hD⟩ := q.c_fixes
  D.toT_eq_one_of_inert hS (D.N_le_K hn) hD hg
theorem not_good : ¬ D.Good q.w := fun ⟨h, _, hg, _, hne⟩ => hne (q.toT_eq_one_of_mem_decomposition h hg)
theorem notMem (hS : D.IsGoodModulus S) : q.w ∉ S := fun h => q.not_good (hS.good _ h q.notMem_pPlaces)
theorem τ_mem (L : D.Layer) : q.τ ∈ L.U := L.unram _ q.notMem_pPlaces q.not_good q.isDeep.isTau.1
theorem split_iff (L : D.Layer) : q.w.Split D.K L.U ↔ q.φ ∈ L.U :=
  ⟨fun h => h ⟨q.isDeep.isFrob.mem_D, q.φK.2⟩, q.isDeep.toIsOver.D_le L.U.isClosed (q.τ_mem L)⟩
theorem split_of_isAnticyclotomic {L : D.Layer} (h : L.IsAnticyclotomic₂) : q.w.Split D.K L.U := by
  obtain ⟨n, hn⟩ := (Layer.isGalPExt (le_top (a := L))).pow_mem
  have hφ := D.K1_le_Kω q.φ_mem_K1
  refine (q.split_iff L).2 (Aux.mem_of_sq_mem L.U.toSubgroup D.p_odd.pow (hn _ hφ) ?_)
  convert mul_mem (inv_mem (L.N_le q.c_φ)) (h.inverts _ hφ) using 1
  group
end Probe

theorem isPrimeSet_primesUnderProbes (Q : Finset D.Probe) : IsPrimeSet D.Kc (primesUnderProbes Q) := by
  refine ⟨CStable.isStable (D := D) ?_ ?_, (Q.finite_toSet.image fun q => q.w.char).subset ?_⟩
  · rintro _ ⟨q, hq, g, hg, rfl⟩
    obtain ⟨n, hn, hD⟩ := q.c_fixes
    refine ⟨q, hq, _, D.conj_mem_K D.c_mem_F (mul_mem hg (inv_mem (D.N_le_K hn))), ?_⟩
    conv_lhs => rw [← Place.mem_D.1 hD]
    simp [mul_smul]
  · rintro k hk _ ⟨q, hq, g, hg, rfl⟩
    exact ⟨q, hq, _, mul_mem hk hg, mul_smul _ _ _⟩
  · rintro _ ⟨_, ⟨q, hq, g, hg, rfl⟩, rfl⟩
    exact ⟨q, hq, by simp⟩

end ArtinSoluble.R.Setting
