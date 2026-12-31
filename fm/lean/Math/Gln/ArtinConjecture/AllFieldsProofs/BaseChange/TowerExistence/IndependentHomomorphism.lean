import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
import Gln.ArtinConjecture.AllFields.Monodromy.LocalFiniteGeneration
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TowerMarkedPrimes
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃

section alg
variable {p : ℕ} [hp : Fact p.Prime]

theorem isUnit_of_toZMod {x : ℤ_[p]} (h : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra hx
  exact h (RingHom.mem_ker.1 (PadicInt.ker_toZMod (p := p) ▸ (IsLocalRing.mem_maximalIdeal x).2 hx))

theorem surjective_of_indep {m r : ℕ} (v : Matrix (Fin m) (Fin r) ℤ_[p])
    (h : LinearIndependent (ZMod p) (v.map PadicInt.toZMod).row) : Function.Surjective v.mulVec := by
  have hs : Function.Surjective (v.map PadicInt.toZMod).mulVec := by
    have := h.rank_matrix
    rw [Matrix.rank, Fintype.card_fin] at this
    exact (LinearMap.range_eq_top (f := (v.map PadicInt.toZMod).mulVecLin)).1 (Submodule.eq_top_of_finrank_eq (this.trans (Module.finrank_fin_fun (ZMod p)).symm))
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 hs
  have hsur : Function.Surjective (PadicInt.toZMod : ℤ_[p] → ZMod p) := ZMod.ringHom_surjective _
  let B' : Matrix (Fin r) (Fin m) ℤ_[p] := B.map (Function.surjInv hsur)
  have e : (v * B').map PadicInt.toZMod = 1 := by
    rw [Matrix.map_mul, ← hB]
    congr 1
    ext i j
    exact Function.surjInv_eq hsur _
  have hu : IsUnit (v * B').det := isUnit_of_toZMod (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, e, Matrix.det_one]
    exact one_ne_zero)
  intro y
  exact ⟨B'.mulVec ((v * B')⁻¹.mulVec y), by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]⟩

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

theorem eq_sum_single {r : ℕ} {A : Type} [AddCommGroup A] [TopologicalSpace A] [T2Space A] (φ φ' : (Fin r → ℤ_[p]) →+ A)
    (hc : Continuous φ) (hc' : Continuous φ') (h : ∀ j, φ (Pi.single j 1) = φ' (Pi.single j 1)) : φ = φ' := by
  refine AddMonoidHom.functions_ext' _ _ _ fun j => ?_
  have := PadicInt.denseRange_natCast.equalizer (hc.comp (continuous_single (A := fun _ => ℤ_[p]) j))
    (hc'.comp (continuous_single (A := fun _ => ℤ_[p]) j)) (funext fun n => ?_)
  · exact AddMonoidHom.ext (congrFun this)
  · have e : Pi.single (M := fun _ => ℤ_[p]) j (n : ℤ_[p]) = n • Pi.single j 1 := by
      rw [← Pi.single_smul, nsmul_one]
    simp only [Function.comp_apply, e, map_nsmul, h j]

theorem exists_extra {k : ℕ} (η : Fin k → G →ₜ* Multiplicative ℤ_[p])
    (hn : ∀ n : ℕ, Finite (G →ₜ* Multiplicative (ZMod (p ^ n))) → p ^ (n * (k + 1)) ≤ Nat.card (G →ₜ* Multiplicative (ZMod (p ^ n))))
    (hi : ∀ c : Fin k → ZMod p, (∀ g, ∑ i, c i * PadicInt.toZMod (η i g).toAdd = 0) → c = 0) :
    ∃ f : G →ₜ* Multiplicative ℤ_[p], ∀ (a : Fin k → ℤ_[p]) (b : ℤ_[p]), ∃ g, (∀ i, (η i g).toAdd = a i) ∧ (f g).toAdd = b := by
  obtain ⟨r, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) G
  let T := CommGroup.torsion G
  have : Fintype T := Fintype.ofFinite T
  let N := Fintype.card T
  let lin {A : Type} [AddCommGroup A] [TopologicalSpace A] (f : G →ₜ* Multiplicative A) : (Fin r → ℤ_[p]) →+ A :=
    { toFun := fun x => (f (e.symm (1, Multiplicative.ofAdd x))).toAdd
      map_zero' := by
        rw [show ((1, Multiplicative.ofAdd 0) : T × Multiplicative (Fin r → ℤ_[p])) = 1 from rfl, map_one, map_one]
        rfl
      map_add' := fun x y => by
        rw [← toAdd_mul, ← map_mul, ← map_mul, Prod.mk_mul_mk, mul_one, ← ofAdd_add] }
  have lc : ∀ {A : Type} [AddCommGroup A] [TopologicalSpace A] (f : G →ₜ* Multiplicative A), Continuous (lin f) :=
    fun f => continuous_toAdd.comp ((map_continuous f).comp ((map_continuous e.symm).comp
      (continuous_const.prodMk continuous_ofAdd)))
  have dec : ∀ g : G, g = ((e g).1 : G) * e.symm (1, (e g).2) := fun g => by
    rw [← he, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
    exact (e.symm_apply_apply g).symm
  have hr : k < r := by
    by_contra hk
    push_neg at hk
    let C := N ^ N
    obtain ⟨n, hC⟩ : ∃ n : ℕ, C < p ^ n := ⟨C, C.lt_pow_self hp.out.one_lt⟩
    let Φ (f : G →ₜ* Multiplicative (ZMod (p ^ n))) : (T → {x : ZMod (p ^ n) // N • x = 0}) × (Fin r → ZMod (p ^ n)) :=
      (fun t => ⟨(f t).toAdd, by rw [← toAdd_pow, ← map_pow, ← SubmonoidClass.coe_pow, pow_card_eq_one]; simp⟩,
        fun j => lin f (Pi.single j 1))
    have inj : Function.Injective Φ := fun f f' h => by
      have h1 : ∀ t : T, f t = f' t := fun t => Multiplicative.toAdd.injective (congrArg Subtype.val (congrFun (congrArg Prod.fst h) t))
      have h2 := eq_sum_single _ _ (lc f) (lc f') fun j => congrFun (congrArg Prod.snd h) j
      refine ContinuousMonoidHom.ext fun g => ?_
      rw [dec g, map_mul, map_mul, h1]
      exact congrArg _ (Multiplicative.toAdd.injective (DFunLike.congr_fun h2 ((e g).2).toAdd))
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    have hfin := Finite.of_injective Φ inj
    have h0 := (hn n hfin).trans (Nat.card_le_card_of_injective Φ inj)
    have hN : Nat.card {x : ZMod (p ^ n) // N • x = 0} ≤ N := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod (p ^ n)) Fintype.card_pos
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod, Nat.card_eq_fintype_card (α := T)] at h0
    have h3 : p ^ (n * (k + 1)) < p ^ (n * (k + 1)) :=
      calc p ^ (n * (k + 1)) ≤ _ := h0
        _ ≤ C * p ^ (n * k) := Nat.mul_le_mul (Nat.pow_le_pow_left hN _) (by
            rw [← pow_mul]; exact Nat.pow_le_pow_right hp.out.pos (Nat.mul_le_mul_left _ hk))
        _ < p ^ n * p ^ (n * k) := Nat.mul_lt_mul_of_pos_right hC (pow_pos hp.out.pos _)
        _ = _ := by rw [← pow_add]; ring_nf
    exact lt_irrefl _ h3
  let v : Fin k → Fin r → ℤ_[p] := fun i j => lin (η i) (Pi.single j 1)
  have val : ∀ i g, (η i g).toAdd = ∑ j, v i j * ((e g).2).toAdd j := fun i g => by
    let φ : (Fin r → ℤ_[p]) →+ ℤ_[p] := AddMonoidHom.mk' (fun x => ∑ j, v i j * x j) fun x y => by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hφ : lin (η i) = φ := eq_sum_single _ φ (lc _)
      (show Continuous fun x : Fin r → ℤ_[p] => ∑ j, v i j * x j by fun_prop) fun j => by
        change v i j = ∑ j', v i j' * Pi.single (M := fun _ => ℤ_[p]) j 1 j'
        simp [Pi.single_apply]
    have ht : η i ((e g).1 : G) = 1 := by
      by_contra h
      obtain ⟨m, hm, hm1⟩ := isOfFinOrder_iff_pow_eq_one.1 ((e g).1.2 : IsOfFinOrder ((e g).1 : G))
      have := congrArg Multiplicative.toAdd (congrArg (η i) hm1)
      rw [map_pow, map_one, toAdd_pow, toAdd_one, nsmul_eq_mul, mul_eq_zero] at this
      exact this.elim (Nat.cast_ne_zero.2 hm.ne') fun h' => h (Multiplicative.toAdd.injective h')
    conv_lhs => rw [dec g, map_mul, ht, one_mul]
    exact DFunLike.congr_fun hφ ((e g).2).toAdd
  have li : LinearIndependent (ZMod p) fun i => PadicInt.toZMod ∘ v i := Fintype.linearIndependent_iff.2 fun c hc => by
    refine fun i => congrFun (hi c fun g => ?_) i
    simp only [val, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [Finset.sum_congr rfl (fun i _ => (mul_assoc (c i) _ _).symm), ← Finset.sum_mul, this, zero_mul]
  obtain ⟨j, hj⟩ : ∃ j, Pi.single (M := fun _ => ZMod p) j 1 ∉ Submodule.span (ZMod p) (Set.range fun i => PadicInt.toZMod ∘ v i) := by
    by_contra h
    push_neg at h
    have top : Submodule.span (ZMod p) (Set.range fun i => PadicInt.toZMod ∘ v i) = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun (ZMod p) (Fin r)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simpa using h j
    have := finrank_range_le_card (R := ZMod p) fun i => PadicInt.toZMod ∘ v i
    rw [Set.finrank, top, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at this
    omega
  refine ⟨⟨⟨⟨fun g => Multiplicative.ofAdd (((e g).2).toAdd j), ?_⟩, fun a b => ?_⟩, ?_⟩, fun a b => ?_⟩
  · simp
  · simp [ofAdd_add]
  · exact continuous_ofAdd.comp ((continuous_apply j).comp (continuous_toAdd.comp (continuous_snd.comp (map_continuous e))))
  · obtain ⟨x, hx⟩ := surjective_of_indep (Matrix.of (Fin.cons (Pi.single j 1) v)) (by
      rw [show ((Matrix.of (Fin.cons (α := fun _ => Fin r → ℤ_[p]) (Pi.single j 1) v)).map PadicInt.toZMod).row =
          Fin.cons (α := fun _ => Fin r → ZMod p) (Pi.single j 1) (fun i => PadicInt.toZMod ∘ v i) from by
        funext i l
        cases i using Fin.cases with
        | zero => simp [Matrix.row, Pi.single_apply, apply_ite PadicInt.toZMod]
        | succ i => simp [Matrix.row]]
      exact linearIndependent_finCons.2 ⟨li, hj⟩) (Fin.cons b a)
    have hx' : ∀ i, ∑ l, Fin.cons (α := fun _ => Fin r → ℤ_[p]) (Pi.single j 1) v i l * x l = Fin.cons (α := fun _ => ℤ_[p]) b a i :=
      congrFun hx
    have he2 : (e (e.symm (1, Multiplicative.ofAdd x))).2.toAdd = x := by simp
    refine ⟨e.symm (1, Multiplicative.ofAdd x), fun i => ?_, ?_⟩
    · rw [val, he2]; simpa using hx' i.succ
    · change (e (e.symm (1, Multiplicative.ofAdd x))).2.toAdd j = b
      rw [he2]; simpa [Pi.single_apply] using hx' 0

end alg

end ArtinAllFieldsProofs.TowerMarkedPrimes
