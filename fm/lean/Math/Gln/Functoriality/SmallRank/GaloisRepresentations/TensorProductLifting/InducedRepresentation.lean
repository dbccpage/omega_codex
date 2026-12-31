import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.Consistency

open scoped NumberField Pointwise Matrix Kronecker
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting
variable {m : ℕ} {F F' E₀ : Fld} {σ : Fin m → G}

lemma Cyc.coset_rep_mem_gal_base (c : Cyc m F F' E₀ σ) (j : Fin m) : σ j ∈ Gal F := Gal_sup_le_left (c.mem j)
lemma Cyc.coset_rep_mem_gal_imaginaryQuadratic (c : Cyc m F F' E₀ σ) (j : Fin m) : σ j ∈ Gal E₀ := Gal_sup_le_right (c.mem j)

lemma Cyc.perm (c : Cyc m F F' E₀ σ) (hm : 0 < m) {g : G} (hg : g ∈ Gal F) :
    ∃ π : Equiv.Perm (Fin m), ∀ i j, (σ i)⁻¹ * g * σ j ∈ Gal F' ↔ j = π i := by
  obtain ⟨ξ, h1, h2, h3⟩ := c.hom
  have : NeZero m := ⟨hm.ne'⟩
  have inj : Function.Injective fun j : Fin m => (j.val : ZMod m) := fun a b h => by
    have := congrArg ZMod.val h
    simp only [ZMod.val_cast_of_lt a.2, ZMod.val_cast_of_lt b.2] at this
    exact Fin.ext this
  let e : Fin m ≃ ZMod m := Equiv.ofBijective _
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp⟩)
  refine ⟨(e.trans (Equiv.subRight (ξ g).toAdd)).trans e.symm, fun i j => ?_⟩
  have a1 := inv_mem (c.coset_rep_mem_gal_base i)
  rw [← h2 _ (mul_mem (mul_mem a1 hg) (c.coset_rep_mem_gal_base j)), h1 _ (mul_mem a1 hg) _ (c.coset_rep_mem_gal_base j), h1 _ a1 _ hg,
    h1.inv (c.coset_rep_mem_gal_base i), h3, h3, Equiv.trans_apply, Equiv.eq_symm_apply, ← toAdd_eq_zero]
  show _ ↔ (j.val : ZMod m) = (i.val : ZMod m) - (ξ g).toAdd
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
  constructor <;> intro h <;> linear_combination h

lemma Cyc.exists_perm_conj_mem_gal_iff (c : Cyc m F F' E₀ σ) (hm : 0 < m) {g : G} (hg : g ∈ Gal (F ⊔ E₀)) :
    ∃ π : Equiv.Perm (Fin m), ∀ i j, (σ i)⁻¹ * g * σ j ∈ Gal (F' ⊔ E₀) ↔ j = π i := by
  obtain ⟨π, h⟩ := c.perm hm (Gal_sup_le_left hg)
  exact ⟨π, fun i j => by
    rw [mem_Gal_sup, h, and_iff_left
      (mul_mem (mul_mem (inv_mem (c.coset_rep_mem_gal_imaginaryQuadratic i)) (Gal_sup_le_right hg)) (c.coset_rep_mem_gal_imaginaryQuadratic j))]⟩

lemma Cyc.conj (c : Cyc m F F' E₀ σ) {g x : G} (hg : g ∈ Gal F) (hx : x ∈ Gal F') :
    g⁻¹ * x * g ∈ Gal F' := by
  obtain ⟨ξ, h1, h2, -⟩ := c.hom
  have hx' := Gal_anti c.sol.1 hx
  have a1 := inv_mem hg
  rw [← h2 _ (mul_mem (mul_mem a1 hx') hg), h1 _ (mul_mem a1 hx') _ hg, h1 _ a1 _ hx',
    h1.inv hg, (h2 x hx').2 hx]; simp

lemma Cyc.diag (c : Cyc m F F' E₀ σ) {x : G} (hx : x ∈ Gal (F' ⊔ E₀)) (i j : Fin m) :
    (σ i)⁻¹ * x * σ j ∈ Gal (F' ⊔ E₀) ↔ j = i := by
  obtain ⟨π, h⟩ := c.exists_perm_conj_mem_gal_iff i.pos (Gal_anti (sup_le_sup_right c.sol.1 _) hx)
  have : i = π i := (h i i).1 (mem_Gal_sup.2 ⟨c.conj (c.coset_rep_mem_gal_base i) (Gal_sup_le_left hx),
    mul_mem (mul_mem (inv_mem (c.coset_rep_mem_gal_imaginaryQuadratic i)) (Gal_sup_le_right hx)) (c.coset_rep_mem_gal_imaginaryQuadratic i)⟩)
  rw [h, ← this]

lemma ind_diag {A : Type} [CommRing A] (c : Cyc m F F' E₀ σ) {θ : G → Aˣ} {w : Rep m A}
    (hw : IsInd (F ⊔ E₀) (F' ⊔ E₀) σ θ w) {x : G} (hx : x ∈ Gal (F' ⊔ E₀)) :
    (w x).val = Matrix.diagonal fun j => (θ ((σ j)⁻¹ * x * σ j) : A) := by
  ext i j
  rw [hw x (Gal_anti (sup_le_sup_right c.sol.1 _) hx), c.diag hx, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem inducedCharacterAbsIrreducible_holds : InducedCharacterAbsIrreducible := by
  classical
  intro m l hl F F' E₀ σ θ w H₀ x j₀ hm hlm hE c hθ hw hi hH hσ hfin x1 x2 x3
  have row : ∀ g ∈ H₀, ∀ i j, (σ i)⁻¹ * g * σ j ∈ Gal (F' ⊔ E₀) → ∀ v : Fin m → kl l,
      ((w g).val *ᵥ v) i = θ ((σ i)⁻¹ * g * σ j) * v j := fun g hg i j h v => by
    obtain ⟨π, hπ⟩ := c.exists_perm_conj_mem_gal_iff hm.pos (hH hg)
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j (fun k _ hk => by
      rw [hi g (hH hg), if_neg (by rw [hπ, ← (hπ i j).1 h]; exact hk), zero_mul]) (by simp),
      hi g (hH hg), if_pos h]
  constructor
  · intro V hV
    refine or_iff_not_imp_left.2 fun h0 => ?_
    obtain ⟨v, v1, v2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨i, hi0⟩ := Function.ne_iff.1 v2
    have g1 := mul_mem (hσ j₀) (inv_mem (hσ i))
    have u1 := hV _ g1 v v1
    have u2 : ((w (σ j₀ * (σ i)⁻¹)).val *ᵥ v) j₀ ≠ 0 := by
      rw [row _ g1 j₀ i (by simp)]; exact mul_ne_zero (Units.ne_zero _) hi0
    generalize (w (σ j₀ * (σ i)⁻¹)).val *ᵥ v = u at u1 u2
    have e0 : (Pi.single j₀ 1 : Fin m → kl l) ∈ V := by
      have a : ((θ ((σ j₀)⁻¹ * x * σ j₀) : kl l) - 1) * u j₀ ≠ 0 := mul_ne_zero (sub_ne_zero.2 fun h =>
        (x3 j₀).1 (Units.ext h) rfl) u2
      convert V.smul_mem (((θ ((σ j₀)⁻¹ * x * σ j₀) : kl l) - 1) * u j₀)⁻¹
        (sub_mem (hV x x1 u u1) u1) using 1
      ext k
      rw [Pi.smul_apply, Pi.sub_apply, row x x1 k k ((c.diag x2 k k).2 rfl), smul_eq_mul]
      by_cases h : k = j₀
      · subst h; rw [Pi.single_eq_same, ← sub_one_mul, inv_mul_cancel₀ a]
      · rw [Pi.single_eq_of_ne h, (x3 k).2 h]; simp
    have e1 : ∀ k, (Pi.single k 1 : Fin m → kl l) ∈ V := fun k => by
      have g2 := mul_mem (hσ k) (inv_mem (hσ j₀))
      obtain ⟨π, hπ⟩ := c.exists_perm_conj_mem_gal_iff hm.pos (hH g2)
      have p1 : j₀ = π k := (hπ k j₀).1 (by simp)
      convert V.smul_mem (θ ((σ k)⁻¹ * (σ k * (σ j₀)⁻¹) * σ j₀) : kl l)⁻¹ (hV _ g2 _ e0) using 1
      ext n
      rw [Pi.smul_apply, row _ g2 n (π n) ((hπ n _).2 rfl), smul_eq_mul]
      by_cases h : n = k
      · subst h; rw [← p1]; simp
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (by rw [p1]; exact π.injective.ne h)]; simp
    refine eq_top_iff.2 fun y _ => ?_
    rw [pi_eq_sum_univ' y]
    exact V.sum_mem fun k _ => V.smul_mem _ (e1 k)
  · let f : H₀ →* GL (Fin m) (kl l) := MonoidHom.mk' (fun g => w g) fun a b => hw _ (hH a.2) _ (hH b.2)
    have e : (f.range : Set _) = w '' H₀ := by ext x; simp [f]
    have fin : Finite f.range := by
      have := hfin; rw [← e] at this; exact this
    obtain ⟨ξ, h1, h2, -⟩ := c.hom
    let ξ' : H₀ →* Multiplicative (ZMod m) := MonoidHom.mk' (fun g => ξ g) fun a b =>
      h1 _ (Gal_sup_le_left (hH a.2)) _ (Gal_sup_le_left (hH b.2))
    have kM : ∀ g : H₀, ξ' g = 1 → (g : G) ∈ Gal (F' ⊔ E₀) := fun g hg =>
      mem_Gal_sup.2 ⟨(h2 _ (Gal_sup_le_left (hH g.2))).1 hg, Gal_sup_le_right (hH g.2)⟩
    refine ⟨f.range, e, fin, ⟨⟨2, ?_⟩⟩, fun hd => ?_⟩
    · have s1 : derivedSeries f.range 1 ≤ ξ'.ker.map f.rangeRestrict := by
        rw [derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_le]
        intro a _ b _
        obtain ⟨a, rfl⟩ := f.rangeRestrict_surjective a
        obtain ⟨b, rfl⟩ := f.rangeRestrict_surjective b
        exact ⟨a * b * a⁻¹ * b⁻¹, by simp [mul_right_comm], by simp [commutatorElement_def]⟩
      rw [derivedSeries_succ, eq_bot_iff]
      refine (Subgroup.commutator_mono s1 s1).trans (Subgroup.commutator_le.2 ?_)
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      refine Subtype.ext (Units.ext ?_)
      show (w a).val * (w b).val = (w b).val * (w a).val
      rw [ind_diag c hi (kM a ha), ind_diag c hi (kM b hb), Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      simp [mul_comm]
    · obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' l hd
      obtain ⟨a, rfl⟩ := f.rangeRestrict_surjective u
      have a1 : ξ' (a ^ m) = 1 := by
        rw [map_pow, ← ofAdd_toAdd (ξ' a), ← ofAdd_nsmul]; simp
      have a2 : (f (a ^ m)) ^ l = 1 := by
        have := congrArg Subtype.val (pow_orderOf_eq_one (f.rangeRestrict a))
        rw [hu] at this
        rw [map_pow, ← pow_mul, mul_comm, pow_mul]
        exact (congrArg (· ^ m) this).trans (one_pow m)
      have a3 : f (a ^ m) = 1 := by
        have b1 := ind_diag c hi (kM _ a1)
        have b2 := congrArg Units.val a2
        change ((w _) ^ l).val = _ at b2
        rw [Units.val_pow_eq_pow_val, b1, Matrix.diagonal_pow, Units.val_one,
          ← Matrix.diagonal_one, Matrix.diagonal_eq_diagonal_iff] at b2
        refine Units.ext (b1.trans ?_)
        rw [Units.val_one, ← Matrix.diagonal_one, Matrix.diagonal_eq_diagonal_iff]
        exact fun j => frobenius_inj (kl l) l (by simpa [frobenius_def] using b2 j)
      have : l ∣ m := hu ▸ orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa using a3))
      exact hlm ((Nat.prime_dvd_prime_iff_eq hl.out hm).1 this)

private lemma generic_entry_of_character {l : ℕ} [Fact l.Prime] (θ : G → (Ol l)ˣ) (g : G) (j : Fin m) :
    (gen (dg (n := m) fun _ => θ) g).val j j = ((θ g : Ol l) : Ql l) := by
  simp [gen, dg]

theorem indEx : IndEx := by
  classical
  intro m W l _ F F' E₀ σ θ hodd hF hE c ch
  have hm := hodd.pos
  have hθ : IsHom (Gal (F' ⊔ E₀)) θ := fun a ha b hb => Units.ext (by
    have := congrArg (fun x : GL (Fin m) (Ol l) => x.val ⟨0, hm⟩ ⟨0, hm⟩) (ch.rep.1 a ha b hb)
    simpa [dg, Matrix.diagonal_mul_diagonal] using this)
  have cθ : ContinuousOn (fun g => ((θ g : Ol l) : Ql l)) (Gal (F' ⊔ E₀)) := by
    simpa only [generic_entry_of_character] using continuousOn_pi.1 (continuousOn_pi.1 ch.rep.2 ⟨0, hm⟩) ⟨0, hm⟩
  let A : G → Matrix (Fin m) (Fin m) (Ol l) := fun g => Matrix.of fun i j =>
    if (σ i)⁻¹ * g * σ j ∈ Gal (F' ⊔ E₀) then (θ ((σ i)⁻¹ * g * σ j) : Ol l) else 0
  have mul : ∀ g ∈ Gal (F ⊔ E₀), ∀ h, A (g * h) = A g * A h := fun g hg h => by
    obtain ⟨π, hπ⟩ := c.exists_perm_conj_mem_gal_iff hm hg
    ext i k : 2
    have p := (hπ i _).2 rfl
    rw [Matrix.mul_apply, Finset.sum_eq_single (π i) (fun j _ hj => by
      simp only [A, Matrix.of_apply]; rw [if_neg (by rw [hπ]; exact hj), zero_mul]) (by simp)]
    simp only [A, Matrix.of_apply, if_pos p]
    have e : (σ i)⁻¹ * (g * h) * σ k = ((σ i)⁻¹ * g * σ (π i)) * ((σ (π i))⁻¹ * h * σ k) := by group
    rw [e]
    simp only [mul_mem_cancel_left p]
    split_ifs with x
    · rw [hθ _ p _ x, Units.val_mul]
    · simp
  have one : A 1 = 1 := by
    ext i j : 2
    simp only [A, Matrix.of_apply, c.diag (one_mem _), Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp [hθ.one]
    · simp [h, Ne.symm h]
  let w : Rep m (Ol l) := fun g => if h : g ∈ Gal (F ⊔ E₀) then
    ⟨A g, A g⁻¹, by rw [← mul g h, mul_inv_cancel, one],
      by rw [← mul _ (inv_mem h), inv_mul_cancel, one]⟩ else 1
  have wv : ∀ g ∈ Gal (F ⊔ E₀), (w g).val = A g := fun g hg => by simp only [w, dif_pos hg]
  have gv : ∀ g ∈ Gal (F ⊔ E₀), ∀ i j, (gen w g).val i j =
      if (σ i)⁻¹ * g * σ j ∈ Gal (F' ⊔ E₀) then ((θ ((σ i)⁻¹ * g * σ j) : Ol l) : Ql l) else 0 :=
    fun g hg i j => by
      show algebraMap (Ol l) (Ql l) ((w g).val i j) = _
      rw [wv g hg]; simp only [A, Matrix.of_apply]; split_ifs <;> simp
  have fM : FiniteDimensional ℚ ↥(F' ⊔ E₀) := fd_sup c.tr.1 hE.fd
  refine ⟨w, fun g hg i j => by rw [wv g hg]; rfl, ⟨fun a ha b hb => Units.ext (by
    rw [Units.val_mul, wv _ ha, wv _ hb, wv _ (mul_mem ha hb), mul a ha]), ?_⟩, fun r hr s hs hs' => ?_⟩
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    refine ContinuousOn.congr (fun g₀ _ => ContinuousAt.continuousWithinAt ?_) fun g hg => gv g hg i j
    have cc : Continuous fun g : G => (σ i)⁻¹ * g * σ j := by fun_prop
    by_cases h : (σ i)⁻¹ * g₀ * σ j ∈ Gal (F' ⊔ E₀)
    · have n := (isOpen_Gal (F' ⊔ E₀)).mem_nhds h
      refine (ContinuousAt.comp (f := fun g : G => (σ i)⁻¹ * g * σ j) (cθ.continuousAt n)
        cc.continuousAt).congr ?_
      filter_upwards [cc.continuousAt.preimage_mem_nhds n] with g hg
      exact (if_pos hg).symm
    · have n := (isClosed_Gal (F' ⊔ E₀)).isOpen_compl.mem_nhds h
      refine (continuousAt_const (y := (0 : Ql l))).congr ?_
      filter_upwards [cc.continuousAt.preimage_mem_nhds n] with g hg
      exact (if_neg hg).symm
  · obtain ⟨X, hX⟩ := hr s hs hs'
    obtain ⟨s₀, t1, t2⟩ := exists_cc c.tr hE
    have nE : ∀ i j, (σ i)⁻¹ * s * σ j * s₀⁻¹ ∈ Gal E₀ := fun i j => by
      have := inv_mul_mem_gal_of_imaginaryQuadratic hE (a := ((σ i)⁻¹ * s * σ j)⁻¹) (b := s₀⁻¹) (by
        rw [inv_mem_iff, mul_mem_cancel_right (c.coset_rep_mem_gal_imaginaryQuadratic j), mul_mem_cancel_left (inv_mem (c.coset_rep_mem_gal_imaginaryQuadratic i))]
        exact hs') (by simpa using t2)
      rwa [inv_inv] at this
    let Y : Matrix (Fin m) (Fin m) (Ql l) := Matrix.of fun i j =>
      if (σ i)⁻¹ * s * σ j ∈ Gal F' then
        ((θ ((σ i)⁻¹ * s * σ j * s₀⁻¹) : Ol l) : Ql l) * eps l (σ j) ^ (m * m - m) else 0
    have u0 : ∀ x, ((θ x : Ol l) : Ql l) ≠ 0 := fun x => by simp
    have hY : IsUnit Y := by
      obtain ⟨π, hπ⟩ := c.perm hm hs
      refine Matrix.mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero Y.mulVecLin).2
        fun v hv => funext fun k => ?_)
      obtain ⟨i, rfl⟩ := π.surjective k
      have := congrFun hv i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at this
      rw [Finset.sum_eq_single (π i) (fun j _ hj => by
        simp only [Y, Matrix.of_apply]; rw [if_neg (by rw [hπ]; exact hj), zero_mul]) (by simp)] at this
      simp only [Y, Matrix.of_apply, if_pos ((hπ i _).2 rfl)] at this
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (u0 _) (pow_ne_zero _ (eps_ne _)))
    have pY : ∀ g ∈ Gal (F ⊔ E₀),
        eps l g ^ (m * m - m) • ((gen w (s * g * s⁻¹)).val * Y * (gen w g).valᵀ) = Y := fun g hg => by
      have hg' : s * g * s⁻¹ ∈ Gal (F ⊔ E₀) := mem_Gal_sup.2 ⟨mul_mem (mul_mem hs
        (Gal_sup_le_left hg)) (inv_mem hs), hE.nml s g (Gal_sup_le_right hg)⟩
      obtain ⟨π, hπ⟩ := c.exists_perm_conj_mem_gal_iff hm hg'
      obtain ⟨ρ, hρ⟩ := c.exists_perm_conj_mem_gal_iff hm hg
      ext i n
      have pa := (hπ i _).2 rfl
      have pb := (hρ n _).2 rfl
      rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single (ρ n) (fun j _ hj => by
        rw [Matrix.transpose_apply, gv g hg, if_neg (by rw [hρ]; exact hj), mul_zero]) (by simp),
        Matrix.mul_apply, Finset.sum_eq_single (π i) (fun j _ hj => by
        rw [gv _ hg', if_neg (by rw [hπ]; exact hj), zero_mul]) (by simp),
        Matrix.transpose_apply, gv g hg, gv _ hg', if_pos pa, if_pos pb]
      simp only [Y, Matrix.of_apply, smul_eq_mul]
      have e3 : eps l (σ n) * eps l ((σ n)⁻¹ * g * σ (ρ n)) = eps l g * eps l (σ (ρ n)) := by
        rw [← eps_mul, ← eps_mul]; congr 1; group
      have e1 : (σ i)⁻¹ * s * σ n = ((σ i)⁻¹ * (s * g * s⁻¹) * σ (π i)) *
          ((σ (π i))⁻¹ * s * σ (ρ n)) * ((σ n)⁻¹ * g * σ (ρ n))⁻¹ := by group
      have nt := nE (π i) (ρ n)
      rw [e1]
      generalize (σ i)⁻¹ * (s * g * s⁻¹) * σ (π i) = a at *
      generalize (σ (π i))⁻¹ * s * σ (ρ n) = t at *
      generalize (σ n)⁻¹ * g * σ (ρ n) = b at *
      simp only [mul_mem_cancel_right (inv_mem (Gal_sup_le_left pb)),
        mul_mem_cancel_left (Gal_sup_le_left pa)]
      split_ifs with x
      · have m1 : t * s₀⁻¹ ∈ Gal (F' ⊔ E₀) := mem_Gal_sup.2 ⟨mul_mem x (inv_mem t1), nt⟩
        have m2 : s₀ * b * s₀⁻¹ ∈ Gal (F' ⊔ E₀) := mem_Gal_sup.2 ⟨mul_mem (mul_mem t1
          (Gal_sup_le_left pb)) (inv_mem t1), hE.nml s₀ b (Gal_sup_le_right pb)⟩
        have e2 : a * (t * s₀⁻¹) = (a * t * b⁻¹ * s₀⁻¹) * (s₀ * b * s₀⁻¹) := by group
        have m3 : a * t * b⁻¹ * s₀⁻¹ ∈ Gal (F' ⊔ E₀) := by
          rw [← mul_mem_cancel_right m2, ← e2]; exact mul_mem pa m1
        have e4 := congrArg (fun x : (Ol l)ˣ => ((x : Ol l) : Ql l))
          ((hθ _ pa _ m1).symm.trans ((congrArg θ e2).trans (hθ _ m3 _ m2)))
        simp only [Units.val_mul, MulMemClass.coe_mul] at e4
        have e5 := ch.pol s₀ t1 t2 b pb
        have e6 := congrArg (· ^ (m * m - m)) e3
        simp only [mul_pow] at e6
        linear_combination (eps l g ^ (m * m - m) * eps l (σ (ρ n)) ^ (m * m - m) *
          ((θ b : Ol l) : Ql l)) * e4 - (((θ (a * t * b⁻¹ * s₀⁻¹) : Ol l) : Ql l) *
          ((θ (s₀ * b * s₀⁻¹) : Ol l) : Ql l) * ((θ b : Ol l) : Ql l)) * e6 +
          (((θ (a * t * b⁻¹ * s₀⁻¹) : Ol l) : Ql l) * eps l (σ n) ^ (m * m - m)) * e5
      · simp
    refine ⟨kroneckerGL₂ X hY.unit, fun g hg => ?_⟩
    have k1 : ∀ x, (gen (tens r w) x).val =
        Matrix.reindex finProdFinEquiv finProdFinEquiv ((gen r x).val ⊗ₖ (gen w x).val) := fun x => by
      ext i j; exact map_mul (algebraMap (Ol l) (Ql l)) _ _
    have k2 : (kroneckerGL₂ X hY.unit).val = Matrix.reindex finProdFinEquiv finProdFinEquiv (X.val ⊗ₖ Y) := rfl
    have k3 : m * m - 1 = (m - 1) + (m * m - m) := by
      have := Nat.le_mul_self m; omega
    rw [k1, k1, k2, k3, pow_add]
    conv_rhs => rw [← hX g hg, ← pY g hg]
    simp only [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_kronecker_mul, smul_smul,
      ← Matrix.kroneckerMap_transpose, Matrix.submatrix_smul, Pi.smul_apply, mul_comm]

end TensorProductLifting
