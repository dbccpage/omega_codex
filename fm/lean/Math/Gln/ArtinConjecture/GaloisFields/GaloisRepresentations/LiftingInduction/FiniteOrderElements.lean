import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGaloisProofs.FiniteOrderAnnihilation

variable {p : ℕ} [Fact p.Prime]

theorem cyclotomicCharModPow_mul (m : ℕ) (g h : G) : epm p m (g * h) = epm p m g * epm p m h := by
  unfold epm
  rw [show (g * h).toRingEquiv = g.toRingEquiv * h.toRingEquiv from rfl, map_mul, Units.val_mul, map_mul]

theorem one_of_fix {m : ℕ} {g : G} (hg : g ∈ Gal (AutomorphyLiftingStatement.cyc (p ^ m))) : epm p m g = 1 := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ m)
  have h1 : ζ ^ (epm p m g).val = ζ ^ 1 := by
    rw [pow_one]
    exact (cyclotomicCharacter.spec p g.toRingEquiv ζ hζ.pow_eq_one).symm.trans (mem_Gal_cyc.1 hg ζ hζ.pow_eq_one)
  have h2 : (epm p m g).val ≡ 1 [MOD p ^ m] := by
    have hh := (IsOfFinOrder.pow_eq_pow_iff_modEq
      (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ m, pow_pos (Fact.out : p.Prime).pos _, hζ.pow_eq_one⟩)).1 h1
    rwa [← hζ.eq_orderOf] at hh
  simpa using (ZMod.natCast_eq_natCast_iff' _ _ _).2 h2

theorem isUnit_cyclotomicCharModPow_pow_sub_one (m k : ℕ) {g : G} (hg : g ∉ Gal (AutomorphyLiftingStatement.cyc p)) : IsUnit (epm p m (g ^ p ^ k) - 1) := by
  have hp : g.toRingEquiv ^ p ^ k = (g ^ p ^ k).toRingEquiv := by
    induction p ^ k with
    | zero => rfl
    | succ j ih => rw [pow_succ, pow_succ, ih]; rfl
  set u : ℤ_[p] := ((cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) with hu
  have he : epm p m (g ^ p ^ k) - 1 = PadicInt.toZModPow m (u ^ p ^ k - 1) := by
    rw [map_sub, map_one, hu, ← Units.val_pow_eq_pow_val, ← map_pow, hp]
    rfl
  rw [he]
  refine IsUnit.map _ ?_
  by_contra hn
  apply hg
  have h0 : PadicInt.toZMod (u ^ p ^ k - 1) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]; exact hn
  have h1 : u - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
    simpa [ZMod.pow_card_pow] using h0
  rw [PadicInt.maximalIdeal_eq_span_p, ← pow_one (p : ℤ_[p]), ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, map_one, sub_eq_zero] at h1
  refine mem_Gal_cyc.2 fun z hz => ?_
  have h2 := cyclotomicCharacter.spec p (n := 1) g.toRingEquiv z (by rwa [pow_one])
  rw [← hu, h1, ZMod.val_one'' (by rw [pow_one]; exact (Fact.out : p.Prime).ne_one), pow_one] at h2
  exact h2

variable {n : ℕ} {A : Type} [CommRing A]

theorem th_one (u : ℤˣ) : th u (1 : GL (Fin n) A) = 1 := by
  unfold th
  split_ifs
  · rfl
  · ext i j; simp [inverseTranspose₆]

theorem chi_one_of_fix {x : Qb} {g : G} (h : g x = x) : chi x g = 1 := if_pos h

theorem mul_fix {δ : Qb} {H : Subgroup G} {ρ : Rep n A} (hρ : IsTwistedGroupHom (chi δ) H ρ) {a b : G} (ha : a ∈ H)
    (hb : b ∈ H) (h : a δ = δ) : ρ (a * b) = ρ a * ρ b := by
  rw [hρ a ha b hb, chi_one_of_fix h]; simp [th]

theorem map_one' {δ : Qb} {H : Subgroup G} {ρ : Rep n A} (hρ : IsTwistedGroupHom (chi δ) H ρ) : ρ 1 = 1 := by
  have h := mul_fix hρ H.one_mem H.one_mem (show (1 : G) δ = δ from rfl)
  rw [one_mul] at h
  exact left_eq_mul.1 h

theorem inv_fix {δ : Qb} {H : Subgroup G} {ρ : Rep n A} (hρ : IsTwistedGroupHom (chi δ) H ρ) {a : G} (ha : a ∈ H)
    (h : a δ = δ) : ρ a⁻¹ = (ρ a)⁻¹ := by
  have := mul_fix hρ ha (H.inv_mem ha) h
  rw [mul_inv_cancel, map_one' hρ] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem pow_fix {δ : Qb} {H : Subgroup G} {ρ : Rep n A} (hρ : IsTwistedGroupHom (chi δ) H ρ) {a : G} (ha : a ∈ H)
    (h : a δ = δ) : ∀ k : ℕ, ρ (a ^ k) = ρ a ^ k
  | 0 => by simpa using map_one' hρ
  | k + 1 => by rw [pow_succ', mul_fix hρ ha (H.pow_mem ha k) h, pow_fix hρ ha h k, pow_succ']

theorem adjointAction_eq_self_of_eq_one {M : Type} [AddCommGroup M] [Module A M] {δ : Qb} {ρ : Rep n A} {g : G} (h1 : ρ g = 1)
    (h2 : g δ = δ) (x : Matrix (Fin n) (Fin n) M) : adM δ ρ g x = x := by
  funext i j
  simp [adM, h1, h2, Matrix.one_apply, ite_smul]

theorem cong_iff (J : Ideal A) (X Y : Matrix (Fin n) (Fin n) A) :
    Cong J X Y ↔ (Ideal.Quotient.mk J).mapMatrix X = (Ideal.Quotient.mk J).mapMatrix Y := by
  constructor
  · intro h; ext i j; exact Ideal.Quotient.eq.2 (h i j)
  · intro h i j; exact Ideal.Quotient.eq.1 (congrFun (congrFun h i) j)

theorem pow_eq_one_of_fin {m : ℕ} (hm : (p : A) ^ m = 0) (t : GL (Fin n) A)
    (ht : Cong (Ring.jacobson A) t.val 1) (hf : (Set.range fun k : ℕ => t ^ p ^ k).Finite) :
    ∃ k, t ^ p ^ k = 1 := by
  obtain ⟨a, b, hab, he⟩ : ∃ a b : ℕ, a < b ∧ t ^ p ^ a = t ^ p ^ b := by
    by_contra hc
    push Not at hc
    refine hf.not_infinite (Set.infinite_range_of_injective fun a b hab => ?_)
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (hc a b h)
    · exact h
    · exact absurd hab.symm (hc b a h)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  refine ⟨a, ?_⟩
  set q := p ^ (d + 1) with hq
  have hq1 : 1 ≤ q := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  set y := t ^ p ^ a with hy
  have hyN : y ^ (q - 1) = 1 := by
    apply mul_right_cancel (b := y)
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq1, hy, ← pow_mul, hq, ← pow_add]
    rw [← add_assoc]
    exact he.symm
  set f := (Ideal.Quotient.mk (Ring.jacobson A)).mapMatrix (m := Fin n) with hfd
  have hfy : f y.val = 1 := by
    rw [hy, Units.val_pow_eq_pow_val, map_pow, (cong_iff _ _ _).1 ht, map_one, one_pow]
  have hN : IsUnit ((q - 1 : ℕ) : A) := by
    rw [Nat.cast_sub hq1, hq, Nat.cast_pow, Nat.cast_one]
    exact IsNilpotent.isUnit_sub_one ⟨m, by rw [← pow_mul, mul_comm, pow_mul, hm, zero_pow (Nat.succ_ne_zero d)]⟩
  have hS : IsUnit (∑ i ∈ Finset.range (q - 1), y.val ^ i) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    set D := (∑ i ∈ Finset.range (q - 1), y.val ^ i).det with hD
    have h1 : Ideal.Quotient.mk (Ring.jacobson A) D = Ideal.Quotient.mk _ (((q - 1 : ℕ) : A) ^ n) := by
      rw [hD, RingHom.map_det, ← hfd, map_sum]
      simp only [map_pow, hfy, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [show ((q - 1 : ℕ) : Matrix (Fin n) (Fin n) (A ⧸ Ring.jacobson A)) = Matrix.diagonal fun _ => ((q - 1 : ℕ) : A ⧸ Ring.jacobson A) from (Matrix.diagonal_natCast _).symm,
        Matrix.det_diagonal]
      simp
    obtain ⟨v, hv⟩ := hN.pow n
    have h2 : D * (↑v⁻¹ : A) - 1 ∈ Ring.jacobson A := by
      rw [← Ideal.Quotient.eq, map_mul, h1, ← hv, ← map_mul, Units.mul_inv, map_one]
    rw [← Ideal.jacobson_bot] at h2
    have h3 := Ideal.mem_jacobson_bot.1 h2 1
    rw [mul_one, sub_add_cancel] at h3
    exact isUnit_of_mul_isUnit_left h3
  have h4 := geom_sum_mul y.val (q - 1)
  rw [← Units.val_pow_eq_pow_val, hyN, Units.val_one, sub_self, hS.mul_right_eq_zero, sub_eq_zero] at h4
  exact Units.ext h4

theorem sign_cases {s : Qb} (hs : ∃ l : ℚ, 0 < l ∧ s ^ 2 = (l : Qb)) (g : G) : g s = s ∨ g s = -s := by
  obtain ⟨l, -, hl⟩ := hs
  exact sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hl, map_ratCast])

theorem conj_cyc {N : ℕ} {g : G} (hg : g ∈ Gal (AutomorphyLiftingStatement.cyc N)) (t : G) : t * g * t⁻¹ ∈ Gal (AutomorphyLiftingStatement.cyc N) := by
  refine mem_Gal_cyc.2 fun z hz => ?_
  have := mem_Gal_cyc.1 hg (t⁻¹ z) (by rw [← map_pow, hz, map_one])
  simp only [AlgEquiv.mul_apply, this]
  exact t.apply_symm_apply z

theorem comm_cyc {N : ℕ} (hN : N ≠ 0) (t g : G) : t * g * t⁻¹ * g⁻¹ ∈ Gal (AutomorphyLiftingStatement.cyc N) := by
  refine mem_Gal_cyc.2 fun z hz => ?_
  have : NeZero N := ⟨hN⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have hc : ∀ (a b : G) (w : Qb), w ^ N = 1 → a (b w) = b (a w) := by
    intro a b w hw
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hw
    obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one (ξ := a ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
    obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one (ξ := b ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
    simp only [map_pow, ← hj, ← hk, ← pow_mul]
    congr 1; ring
  simp only [AlgEquiv.mul_apply]
  rw [hc g t⁻¹ _ (by rw [← map_pow, hz, map_one])]
  have e1 : g (g⁻¹ z) = z := g.apply_symm_apply z
  rw [e1]
  exact t.apply_symm_apply z

theorem kill {M : Type} [AddCommGroup M] [Module A M] {c : A} {P : Set (Matrix (Fin n) (Fin n) A)}
    (hP : ∀ X, c • X ∈ Submodule.span A P) {B : Type} [AddCommGroup B]
    (φ : Matrix (Fin n) (Fin n) M →+ B) (hφ : ∀ e ∈ P, ∀ x : M, φ (tn e x) = 0)
    (z : Matrix (Fin n) (Fin n) M) : φ (c • z) = 0 := by
  let K : Submodule A (Matrix (Fin n) (Fin n) A) :=
    { carrier := {X | ∀ x : M, φ (tn X x) = 0}
      add_mem' := fun {a b} ha hb x => by
        rw [show tn (a + b) x = tn a x + tn b x by funext i j; simp [tn, add_smul], map_add, ha, hb, add_zero]
      zero_mem' := fun x => by
        rw [show tn (0 : Matrix (Fin n) (Fin n) A) x = 0 by funext i j; simp [tn], map_zero]
      smul_mem' := fun r a ha x => by
        rw [show tn (r • a) x = tn a (r • x) by funext i j; simp [tn, smul_smul, mul_comm], ha] }
  have hK : Submodule.span A P ≤ K := Submodule.span_le.2 hφ
  have e : c • z = ∑ i, ∑ j, tn (c • Matrix.single i j (1 : A)) (z i j) := by
    funext a b
    simp [tn, Matrix.sum_apply, Matrix.single_apply, ite_smul, ite_and]
  rw [e, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_eq_zero fun j _ => hK (hP _) (z i j)

theorem main (hPF : ProjFacts) : LemmaB7_1 := by
  intro p _ m ν δ s F W A _ ρ M _ _ _ y hM hy hsm hrefl
  have hhom := hM.lift.hom
  obtain ⟨hex, hconj, -⟩ := hPF p δ s F A ρ hM.p7 hM.ok hM.ringComplete hM.lift
  have hWk : Gal W ≤ Gal (kF δ F) := Gal_anti hM.w.k
  have hkd : ∀ g ∈ Gal (kF δ F), g δ = δ := fun g hg => mem_Gal.1 hg δ
    ((le_sup_right : _ ≤ kF δ F) (IntermediateField.subset_adjoin ℚ _ rfl))
  have hkF : Gal (kF δ F) ≤ Gal F := Gal_anti le_sup_left
  have hWn : ∀ t ∈ Gal F, ∀ g ∈ Gal W, t * g * t⁻¹ ∈ Gal W := hM.w.gal.2
  have hproj : ∀ e ∈ InvolutionProjectors (Gal (kF δ F)) ρ, ∃ g, Refl p s F W g ∧ IsProj (ρ g) e := by
    intro e he
    obtain ⟨g₀, hg₀⟩ := hM.w.refl
    obtain ⟨h0F, h0W, h0s⟩ := hg₀
    obtain ⟨h0W, h0c⟩ := mem_Gal_sup.1 h0W
    obtain ⟨e₀, he₀, hp₀, -⟩ := hex g₀ (hWk h0W) h0s
    obtain ⟨t, ht, rfl⟩ := (hconj e₀ he₀).2 e he
    have htF := hkF ht
    refine ⟨t * g₀ * t⁻¹, ⟨(Gal F).mul_mem ((Gal F).mul_mem htF h0F) ((Gal F).inv_mem htF),
      mem_Gal_sup.2 ⟨hWn t htF g₀ h0W, conj_cyc h0c t⟩, ?_⟩, ?_⟩
    · intro h
      apply h0s
      simp only [AlgEquiv.mul_apply] at h
      have h' : g₀ (t⁻¹ s) = t⁻¹ s := by
        apply t.injective
        rw [h]
        exact (t.apply_symm_apply s).symm
      rcases sign_cases hM.ok.re t⁻¹ with h2 | h2 <;> rw [h2] at h'
      · exact h'
      · rw [map_neg] at h'; exact neg_inj.1 h'
    · have hρ : ρ (t * g₀ * t⁻¹) = ρ t * ρ g₀ * (ρ t)⁻¹ := by
        rw [mul_fix hhom ((Gal F).mul_mem htF h0F) ((Gal F).inv_mem htF)
          (hkd _ ((Gal _).mul_mem ht (hWk h0W))), mul_fix hhom htF h0F (hkd t ht), inv_fix hhom htF (hkd t ht)]
      rw [hρ]
      set T := ρ t with hT
      obtain ⟨h1, h2, h3⟩ := hp₀
      refine ⟨?_, ?_, ?_⟩
      · calc _ = T.val * (e₀ * (T⁻¹.val * T.val) * e₀) * T⁻¹.val := by simp only [mul_assoc]
          _ = _ := by rw [Units.inv_mul, mul_one, h1]
      · show _ * _ = _ * _
        simp only [Units.val_mul]
        calc _ = T.val * (e₀ * (T⁻¹.val * T.val) * (ρ g₀).val) * T⁻¹.val := by simp only [mul_assoc]
          _ = T.val * ((ρ g₀).val * (T⁻¹.val * T.val) * e₀) * T⁻¹.val := by
            rw [Units.inv_mul, mul_one, mul_one, h2.eq]
          _ = _ := by simp only [mul_assoc]
      · rw [cong_iff] at h3 ⊢
        have hr := (cong_iff _ _ _).1 (hM.lift.red t htF)
        have hc : sg p A (chi s t) * eb p A = eb p A * sg p A (chi s t) := by
          simp only [sg, eb, Matrix.diagonal_mul_diagonal, mul_comm]
        rw [map_mul, map_mul, h3, hr, ← map_mul, hc, map_mul, ← hr, mul_assoc, ← map_mul, Units.mul_inv,
          map_one, mul_one]
  let z : G → Matrix (Fin p) (Fin p) M →+ ZMod (p ^ m) :=
    fun g => (AddMonoidHom.mulLeft ((p ^ ν : ℕ) : ZMod (p ^ m))).comp (y g)
  have hz : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x,
      z (g * h) x = z g x + epm p m g * z h (adM δ ρ g⁻¹ x) := fun g hg h hh x => by
    simp only [z, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft, hy g hg h hh x]
    ring
  have hker : ∀ h ∈ Gal F, h ∈ Gal W → h ∈ Gal (AutomorphyLiftingStatement.cyc p) → h s = s → ρ h = 1 →
      ∀ x, z h x = 0 ∧ epm p m h = 1 ∧ adM δ ρ h⁻¹ x = x := by
    intro h hF hW hc hs h1 x
    have hd : h δ = δ := hkd h (hWk hW)
    have he : epm p m h = 1 := one_of_fix (hM.w.cyc m (mem_Gal_sup.2 ⟨hW, hc⟩))
    have ha : ∀ x : Matrix (Fin p) (Fin p) M, adM δ ρ h⁻¹ x = x :=
      adjointAction_eq_self_of_eq_one (by rw [inv_fix hhom hF hd, h1, inv_one]) (hkd _ ((Gal _).inv_mem (hWk hW)))
    refine ⟨?_, he, ha x⟩
    have hk : ∀ e ∈ InvolutionProjectors (Gal (kF δ F)) ρ, ∀ x : M, y h (tn e x) = 0 := by
      intro e hE x
      obtain ⟨g, hg, hp⟩ := hproj e hE
      obtain ⟨hgF, hgW, hgs⟩ := hg
      have hR : Refl p s F W (h * g) := by
        refine ⟨(Gal F).mul_mem hF hgF, (Gal _).mul_mem (mem_Gal_sup.2 ⟨hW, hc⟩) hgW, ?_⟩
        rw [AlgEquiv.mul_apply]
        intro h2
        exact hgs (h.injective (h2.trans hs.symm))
      have := hy h hF g hgF (tn e x)
      rw [hrefl _ hR e (by rw [mul_fix hhom hF hgF hd, h1, one_mul]; exact hp), ha, he,
        hrefl g ⟨hgF, hgW, hgs⟩ e hp x, mul_zero, add_zero] at this
      exact this.symm
    have := kill hM.span (y h) hk x
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul] at this
    simpa [z] using this
  obtain ⟨g₁, hg₁W, hg₁s, hg₁c⟩ := hM.w.mu
  have hg₁F : g₁ ∈ Gal F := hkF (hWk hg₁W)
  have hg₁d := hkd g₁ (hWk hg₁W)
  obtain ⟨k, hk⟩ := pow_eq_one_of_fin hM.pm (ρ g₁) (by
      have := hM.lift.red g₁ hg₁F
      rw [chi_one_of_fix hg₁s] at this
      simpa [sg] using this)
    (hM.fin.subset (by
      rintro _ ⟨i, rfl⟩
      exact ⟨g₁ ^ p ^ i, (Gal F).pow_mem hg₁F _, pow_fix hhom hg₁F hg₁d _⟩))
  rw [← pow_fix hhom hg₁F hg₁d] at hk
  obtain ⟨v, hv⟩ := isUnit_cyclotomicCharModPow_pow_sub_one m k hg₁c
  set g := g₁ ^ p ^ k with hgdef
  have hgW : g ∈ Gal W := (Gal W).pow_mem hg₁W _
  have hgF : g ∈ Gal F := (Gal F).pow_mem hg₁F _
  have hgs : g s = s := by
    rw [hgdef]
    induction p ^ k with
    | zero => rfl
    | succ j ih => rw [pow_succ, AlgEquiv.mul_apply, hg₁s, ih]
  have hgd : g δ = δ := hkd g (hWk hgW)
  refine ⟨(AddMonoidHom.mulLeft (↑v⁻¹ : ZMod (p ^ m))).comp (z g), fun t ht x => ?_⟩
  set c := t * g * t⁻¹ * g⁻¹ with hcdef
  have hti : t⁻¹ ∈ Gal F := (Gal F).inv_mem ht
  have hcW : c ∈ Gal W := (Gal W).mul_mem (hWn t ht g hgW) ((Gal W).inv_mem hgW)
  have hcF : c ∈ Gal F := hkF (hWk hcW)
  have hcs : c s = s := by
    have hi : g⁻¹ s = s := by conv_lhs => rw [← hgs]; exact g.symm_apply_apply s
    simp only [hcdef, AlgEquiv.mul_apply, hi]
    have : g (t⁻¹ s) = t⁻¹ s := by
      rcases sign_cases hM.ok.re t⁻¹ with h2 | h2 <;> rw [h2]
      · exact hgs
      · rw [map_neg, hgs]
    rw [this]
    exact t.apply_symm_apply s
  have hc1 : ρ c = 1 := by
    have hd1 : (t * g * t⁻¹) δ = δ := hkd _ (hWk (hWn t ht g hgW))
    rw [hcdef, mul_fix hhom ((Gal F).mul_mem ((Gal F).mul_mem ht hgF) hti) ((Gal F).inv_mem hgF) hd1,
      inv_fix hhom hgF hgd, hk, inv_one, mul_one, hhom _ ((Gal F).mul_mem ht hgF) _ hti,
      show chi δ (t * g) = chi δ t by simp [chi, AlgEquiv.mul_apply, hgd],
      hhom t ht g hgF, hk, th_one, mul_one, ← hhom t ht _ hti, mul_inv_cancel, map_one' hhom]
  obtain ⟨hzc, hec, hac⟩ := hker c hcF hcW (comm_cyc (Fact.out : p.Prime).ne_zero t g) hcs hc1 x
  have hag : adM δ ρ g⁻¹ x = x := adjointAction_eq_self_of_eq_one (by rw [inv_fix hhom hgF hgd, hk, inv_one])
    (hkd _ ((Gal _).inv_mem (hWk hgW))) x
  have h1 := hz t ht g hgF x
  have h2 := hz g hgF t ht x
  have h3 := hz c hcF (g * t) ((Gal F).mul_mem hgF ht) x
  rw [show c * (g * t) = t * g by rw [hcdef]; group] at h3
  rw [h1, hzc, hec, hac, h2, hag] at h3
  have hv' : (↑v⁻¹ : ZMod (p ^ m)) * (epm p m g - 1) = 1 := by rw [← hv, Units.inv_mul]
  simp only [z, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft] at h3 ⊢
  linear_combination -(↑v⁻¹ : ZMod (p ^ m)) * h3 - ((p ^ ν : ℕ) : ZMod (p ^ m)) * y t x * hv'

end ArtinGaloisProofs.FiniteOrderAnnihilation

theorem ArtinGalois.DeformationLinkStatements.n_b71_holds : ArtinGalois.DeformationLinkStatements.N_b71 := ArtinGaloisProofs.FiniteOrderAnnihilation.main
