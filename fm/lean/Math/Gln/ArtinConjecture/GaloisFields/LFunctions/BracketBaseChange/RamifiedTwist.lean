import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketBaseChange.PlaceFibres
import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketBaseChange.AbsoluteConvergence
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z Polynomial Pointwise
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BracketBaseChangeFromLocalFactors
open ArtinGalois.ZZ
variable {p : ℕ} [Fact p.Prime]

theorem sup_inertia {v : QPlace} {G : Subgroup GQ} {x : GQ} (h : x ∈ v.D ⊓ G ⊔ v.I) :
    ∃ d ∈ v.D ⊓ G, d⁻¹ * x ∈ v.I := by
  have hn : ∀ d ∈ v.D, d ∈ Subgroup.normalizer (v.I : Set GQ) := fun d hd =>
    Subgroup.mem_normalizer_iff.2 fun h => ⟨fun hh => QPlace.conj_mem_I hd hh, fun hh => by
      simpa [mul_assoc] using QPlace.conj_mem_I (v.D.inv_mem hd) hh⟩
  have h' : x ∈ ((v.D ⊓ G : Subgroup GQ) : Set GQ) * (v.I : Set GQ) := by
    rw [← Subgroup.coe_mul_of_left_le_normalizer_right _ _ fun d hd => hn d (Subgroup.mem_inf.1 hd).1]
    exact h
  obtain ⟨d, hd, i, hi, rfl⟩ := h'
  exact ⟨d, hd, by simpa using hi⟩

theorem exists_isFrobenius₂ (π : Form) (v : QPlace) : ∃ φ, ArtinSoluble.Z.IsFrob π.G v φ := by
  obtain ⟨φ, hφ⟩ := v.exists_isFrob
  obtain ⟨d, hd, hi⟩ := sup_inertia (((ArtinSoluble.Main.LayerFamilies.resDeg_spec (k := π.K) hφ).2 _).2 dvd_rfl)
  refine ⟨d, hd.2, φ, hφ, ?_⟩
  have h2 : ((φ ^ resDeg π.K.fixingSubgroup v)⁻¹ * d) ∈ v.I := by simpa using v.I.inv_mem hi
  exact h2

theorem twist_trivial {ι : ℂ →+* ℂ_[p]} {π π' : Form} {χ : GQ → ℂ_[p]} (h : π.IsTwist ι χ π')
    (h1 : ∀ g ∈ π.G, χ g = 1) : π.IsConj 1 π' := by
  refine ⟨fun g => by simp [h.field], h.frob.mono fun v hv => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_isFrobenius₂ π v
  have e := hv φ hφ
  rw [h1 φ hφ.1, map_one, one_mul, comp_X] at e
  rw [one_smul]
  exact Polynomial.map_injective ι ι.injective e

theorem eventually_nonempty {P : QPlace → Prop} (h : ∀ᶠ v in almostAll, P v) : ∃ v, P v := by
  obtain ⟨s, hs, hP⟩ := Filter.mem_comap.1 h
  obtain ⟨n, hn⟩ := Filter.mem_atTop_sets.1 hs
  obtain ⟨l, hl, hl'⟩ := Nat.exists_infinite_primes n
  obtain ⟨v, rfl⟩ := QPlace.exists_char_eq hl'
  exact ⟨v, hP (hn _ hl)⟩

theorem natDegree_ofRoots (a : Multiset ℂ) : (ofRoots a).natDegree = a.countP (· ≠ 0) := by
  induction a using Multiset.induction with
  | empty => simp [ofRoots]
  | cons z a ih =>
    rw [ArtinSoluble.Z.ofRoots_cons, Multiset.countP_cons]
    by_cases hz : z = 0
    · simp [hz, ih]
    · have hd : (1 - C z * X : ℂ[X]).natDegree = 1 := by
        rw [sub_eq_neg_add, ← neg_mul, ← map_neg C z, ← map_one (C : ℂ →+* ℂ[X]), natDegree_linear (neg_ne_zero.2 hz)]
      rw [natDegree_mul (fun e => by simp [e] at hd) (ArtinSoluble.Z.ofRoots_ne_zero a), hd, ih, if_pos hz, add_comm]

theorem natDegree_unr {π : Form} {v : QPlace} (h : π.Unr v) : (π.euler (π.pl v)).natDegree = π.N := by
  obtain ⟨V, hV, u⟩ := h
  obtain ⟨Φ, hΦ⟩ := Form.FC.exists_frob (LocalCorrespondence.lf (π.pl v))
  let c : ℂ := ((LocalCorrespondence.lf (π.pl v)).q : ℂ) ^ (-π.x : ℂ)
  have hc : c ≠ 0 := fun e => Form.FC.q_ne _ ((Complex.cpow_eq_zero_iff _ _).1 e).1
  have he : π.euler (π.pl v) = ofRoots (((V.ρ Φ).charpoly.roots).map (c * ·)) := by
    refine Polynomial.funext fun t => (hV.eval_euler hΦ t).trans ?_
    have top : V.inertiaInvariantsKerMonodromy = ⊤ := eq_top_iff.2 fun y _ =>
      Form.FC.mem_inertiaInvariants_ker_monodromy₂.2 ⟨Form.FC.mem_inv.1 (u.2 ▸ trivial), by simp [u.1]⟩
    have k : (V.ρ Φ ^ 1).charpolyRev = ofRoots ((V.ρ Φ).charpoly.roots.map (· ^ 1)) :=
      Polynomial.map_id.symm.trans (ArtinSoluble.Z.charpolyRev_pow (.id ℂ) _ 1)
    simp only [pow_one, Multiset.map_id'] at k
    have d : (V.ρ Φ).charpolyRev.eval (t * c) = (1 - (t * c) • V.ρ Φ).det :=
      (RingHom.map_det (evalRingHom (t * c)) _).trans (congrArg _ (by
        ext i j; by_cases h : i = j <;> simp [h, mul_comm (t * c)]))
    refine Eq.trans ?_ (show (ofRoots (V.ρ Φ).charpoly.roots).eval (t * c) = _ by
      simp [ofRoots, eval_multiset_prod, Multiset.map_map, mul_comm t c, mul_left_comm, mul_assoc])
    rw [← k, d, ← LinearMap.det_toLin', ← LinearMap.det_conj _ (.ofTop _ top), map_sub, map_smul, Matrix.toLin'_one]
    rfl
  have hz : (0 : ℂ) ∉ (V.ρ Φ).charpoly.roots := fun h0 => by
    have hu : IsUnit (V.ρ Φ) := (Group.isUnit Φ).map V.ρ
    have := (Matrix.isUnit_iff_isUnit_det _).1 hu
    apply this.ne_zero
    have h1 := (mem_roots (Matrix.charpoly_monic _).ne_zero).1 h0
    rw [Matrix.det_eq_sign_charpoly_coeff, coeff_zero_eq_eval_zero, h1.eq_zero, mul_zero]
  rw [he, natDegree_ofRoots, Multiset.countP_eq_card.2, Multiset.card_map,
    ← (IsAlgClosed.splits (V.ρ Φ).charpoly).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · rfl
  · simp only [Multiset.mem_map]
    rintro _ ⟨z, hz', rfl⟩
    exact mul_ne_zero hc fun e => hz (e ▸ hz')

theorem rank_eq_of_baseChange (LW : LocWell) {π π₁ : Form} (h : π.IsBC π₁) (htc : IsOverTotallyComplexField π) (htc₁ : IsOverTotallyComplexField π₁) : π₁.N = π.N := by
  obtain ⟨v, ⟨a, ha, ha₁⟩, hu, hu₁⟩ := eventually_nonempty (h.frob.and ((LW.2.2.1 π htc).and (LW.2.2.1 π₁ htc₁)))
  rw [← natDegree_unr hu₁, ← natDegree_unr hu, ha, ha₁, natDegree_ofRoots, natDegree_ofRoots, Multiset.countP_map,
    ← Multiset.countP_eq_card_filter]
  exact Multiset.countP_congr rfl fun z _ => by simp [pow_eq_zero_iff (h.deg_ne_zero v)]

theorem prime_chars {G G₁ : Subgroup GQ} {v : QPlace} {I : Type} [Fintype I] (α : I → GQ → ℂ_[p])
    (hcard : Fintype.card I = G₁.relIndex G) (hp : (Fintype.card I).Prime)
    (hc : ∀ i, IsChar G Set.univ (α i) ∧ ∀ g ∈ G₁, α i g = 1) (hd : ∀ i j, i ≠ j → ∃ g ∈ G, α i g ≠ α j g)
    {i₀ : I} {k : GQ} (hk : k ∈ G) (hkI : k ∈ v.I) (hne : α i₀ k ≠ 1) :
    (∃ j, ∀ g ∈ G, α j g = 1) ∧ ∀ g ∈ G, ∃ k' ∈ G, k' ∈ v.I ∧ g * k' ∈ G₁ := by
  let F : I → (G →* ℂ_[p]) := fun i =>
    { toFun := fun g => α i g, map_one' := (hc i).1.one, map_mul' := fun a b => (hc i).1.mul a a.2 b b.2 }
  set K := (F i₀).ker with hK
  have hsub : G₁.subgroupOf G ≤ K := fun g hg => MonoidHom.mem_ker.2 ((hc i₀).2 g.1 hg)
  have hidx : (G₁.subgroupOf G).index = Fintype.card I := hcard.symm
  have hKi : K.index ≠ 1 := fun e => hne (by
    have : (⟨k, hk⟩ : G) ∈ K := by rw [Subgroup.index_eq_one.1 e]; trivial
    exact MonoidHom.mem_ker.1 this)
  have hKeq : G₁.subgroupOf G = K := by
    have h2 := Subgroup.relIndex_mul_index hsub
    rw [hidx] at h2
    have h3 := (hp.eq_one_or_self_of_dvd _ ⟨_, (mul_comm _ _).trans h2 |>.symm⟩).resolve_left hKi
    rw [h3] at h2
    have h4 : (G₁.subgroupOf G).relIndex K = 1 := (Nat.mul_eq_right hp.ne_zero).1 h2
    exact le_antisymm hsub (Subgroup.relIndex_eq_one.1 h4)
  have hKn : K.index = Fintype.card I := hKeq ▸ hidx
  have : Fact (Fintype.card I).Prime := ⟨hp⟩
  have hcardQ : Nat.card (G ⧸ K) = Fintype.card I := hKn
  have hk0 : (QuotientGroup.mk ⟨k, hk⟩ : G ⧸ K) ≠ 1 := fun e => hne (MonoidHom.mem_ker.1 ((QuotientGroup.eq_one_iff _).1 e))
  have : Finite (G ⧸ K) := Nat.finite_of_card_ne_zero (hcardQ ▸ hp.ne_zero)
  have gen : ∀ g : G, ∃ m : ℕ, g * (⟨k, hk⟩ : G) ^ m ∈ K := fun g => by
    obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1
      (mem_powers_of_prime_card hcardQ (g' := (QuotientGroup.mk g : G ⧸ K)⁻¹) hk0)
    exact ⟨m, (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, hm, mul_inv_cancel])⟩
  have mem : ∀ g : G, g ∈ K → g.1 ∈ G₁ := fun g hg => by rwa [← hKeq] at hg
  refine ⟨?_, fun g hg => ?_⟩
  · have inj : Function.Injective fun i => α i k := fun i j e => by_contra fun hij => by
      obtain ⟨g, hg, hne'⟩ := hd i j hij
      obtain ⟨m, hm⟩ := gen ⟨g, hg⟩
      have hi := (hc i).2 _ (mem _ hm)
      have hj := (hc j).2 _ (mem _ hm)
      change F i (⟨g, hg⟩ * ⟨k, hk⟩ ^ m) = 1 at hi
      change F j (⟨g, hg⟩ * ⟨k, hk⟩ ^ m) = 1 at hj
      rw [map_mul, map_pow] at hi hj
      change α i g * α i k ^ m = 1 at hi
      change α j g * α j k ^ m = 1 at hj
      rw [show α j k = α i k from e.symm] at hj
      exact hne' (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hi) (hi.trans hj.symm))
    have hroot : Finset.univ.image (fun i => α i k) ⊆ nthRootsFinset (Fintype.card I) (1 : ℂ_[p]) := fun z hz => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      rw [mem_nthRootsFinset hp.pos]
      have hm : (⟨k, hk⟩ : G) ^ Fintype.card I ∈ K := hKn ▸ K.pow_index_mem _
      have := (hc i).2 _ (mem _ hm)
      change F i (⟨k, hk⟩ ^ Fintype.card I) = 1 at this
      rwa [map_pow] at this
    have h1 : (1 : ℂ_[p]) ∈ Finset.univ.image fun i => α i k := by
      rw [Finset.eq_of_subset_of_card_le hroot]
      · simp [mem_nthRootsFinset hp.pos]
      · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, nthRootsFinset_def]
        exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h1
    refine ⟨j, fun g hg => ?_⟩
    obtain ⟨m, hm⟩ := gen ⟨g, hg⟩
    have := (hc j).2 _ (mem _ hm)
    change F j (⟨g, hg⟩ * ⟨k, hk⟩ ^ m) = 1 at this
    rw [map_mul, map_pow] at this
    change α j g * α j k ^ m = 1 at this
    rwa [hj, one_pow, mul_one] at this
  · obtain ⟨m, hm⟩ := gen ⟨g, hg⟩
    exact ⟨k ^ m, G.pow_mem hk m, v.I.pow_mem hkI m, mem _ hm⟩

theorem twist_euler_one (LW : LocWell) {ι : ℂ →+* ℂ_[p]} {π π₁ : Form} (hbc : π.IsBC π₁) (htc : IsOverTotallyComplexField π) (htc₁ : IsOverTotallyComplexField π₁)
    {I : Type} [Fintype I] (α : I → GQ → ℂ_[p]) (π' : I → Form)
    (hcard : Fintype.card I = π₁.G.relIndex π.G) (hp : (Fintype.card I).Prime)
    (hc : ∀ i, IsChar π.G Set.univ (α i) ∧ ∀ g ∈ π₁.G, α i g = 1) (hd : ∀ i j, i ≠ j → ∃ g ∈ π.G, α i g ≠ α j g)
    (ht : ∀ i, π.IsTwist ι (α i) (π' i)) {v : QPlace} (hu : π.Unr v)
    (he : ∀ s : Finset QPlace, Set.BijOn π₁.pl s (fib π π₁ v) →
      ∏ i, (π' i).euler ((π' i).pl v) = ∏ w ∈ s, (π₁.euler (π₁.pl w)).comp (X ^ (resDeg π₁.G w / resDeg π.G w)))
    {i : I} {k : GQ} (hk : k ∈ π.G) (hkI : k ∈ v.I) (hne : α i k ≠ 1) :
    (π' i).euler ((π' i).pl v) = 1 := by
  obtain ⟨⟨j, hj⟩, hg⟩ := prime_chars α hcard hp hc hd hk hkI hne
  have hij : i ≠ j := fun e => hne (e ▸ hj k hk)
  have hb : Set.BijOn π₁.pl (({v} : Finset QPlace) : Set QPlace) (fib π π₁ v) := by
    refine ⟨fun w hw => ?_, fun a ha b hb _ => ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_singleton] at hw
      exact ⟨w, hw ▸ rfl, rfl⟩
    · rw [Finset.mem_coe, Finset.mem_singleton] at ha hb
      rw [ha, hb]
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨g, hg', rfl⟩ := (place_eq_iff₂ π).1 (show π.pl v = π.pl w from hw.symm)
      obtain ⟨k', -, hkI', hk₁⟩ := hg g hg'
      refine ⟨v, by simp, ?_⟩
      rw [← π₁.place_smul₄ hk₁ v, mul_smul, (QPlace.mem_D.1 (QPlace.I_le_D v hkI'))]
  have hf : resDeg π₁.G v = resDeg π.G v := by
    have e : v.D ⊓ π.G ⊔ v.I = v.D ⊓ π₁.G ⊔ v.I := by
      refine le_antisymm (sup_le (fun g hg' => ?_) le_sup_right) (sup_le_sup_right (inf_le_inf_left _ hbc.le) _)
      obtain ⟨k', -, hkI', hk₁⟩ := hg g hg'.2
      have h1 : g * k' ∈ v.D ⊓ π₁.G := ⟨v.D.mul_mem hg'.1 (QPlace.I_le_D v hkI'), hk₁⟩
      simpa using mul_mem (Subgroup.mem_sup_left (T := v.I) h1) (inv_mem (Subgroup.mem_sup_right (S := v.D ⊓ π₁.G) hkI'))
    rw [resDeg, resDeg, e]
  have h := he _ hb
  rw [Finset.prod_singleton, hf, Nat.div_self (Nat.pos_of_ne_zero (π.resDeg_ne_zero v)), pow_one, comp_X] at h
  have hne0 : ∀ l, (π' l).euler ((π' l).pl v) ≠ 0 := fun l e => by simpa [e] using euler_eval_zero (π' l) ((π' l).pl v)
  have hsum : ∑ l, ((π' l).euler ((π' l).pl v)).natDegree ≤ π.N := by
    rw [← natDegree_prod _ _ fun l _ => hne0 l, h]
    exact (LW.2.1 π₁ _).trans (rank_eq_of_baseChange LW hbc htc htc₁).le
  have hjN : ((π' j).euler ((π' j).pl v)).natDegree = π.N := by
    have := ((LW.2.2.2 π (π' j) 1 htc (twist_trivial (ht j) hj)).2.2 v).1
    rw [one_smul] at this
    rw [this, natDegree_unr hu]
  have h0 : ((π' i).euler ((π' i).pl v)).natDegree = 0 := by
    have := Finset.sum_le_sum_of_subset (f := fun l => ((π' l).euler ((π' l).pl v)).natDegree)
      (Finset.subset_univ ({i, j} : Finset I))
    rw [Finset.sum_pair hij, hjN] at this
    omega
  rw [eq_C_of_natDegree_eq_zero h0, coeff_zero_eq_eval_zero, euler_eval_zero, map_one]

end ArtinGaloisProofs.BracketBaseChangeFromLocalFactors
