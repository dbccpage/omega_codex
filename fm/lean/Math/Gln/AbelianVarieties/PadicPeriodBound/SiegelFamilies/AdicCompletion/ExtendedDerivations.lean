import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.Constants
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.Cohomology
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.LocalisedBaseChange

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.M
variable {q : ℕ} [Fact q.Prime] {E : Type} [NormedCommRing E] [IsUltrametricDist E] [NormedAlgebra ℚ_[q] E] [CompleteSpace E]
variable {n g : ℕ} {κ A Λ R : Type} [CommRing A] [CommRing Λ] [CommRing R]

theorem lift_surj {T Q M : Type} [CommRing T] [CommRing Q] [CommRing M] (c : T →+* Q) (hc : Function.Surjective c) (F : T →+* M)
    (h : ∀ x, c x = 0 → F x = 0) : ∃ G : Q →+* M, ∀ x, G (c x) = F x :=
  ⟨c.liftOfRightInverse _ (Function.rightInverse_surjInv hc) ⟨F, h⟩, fun x => c.liftOfRightInverse_comp_apply _ _ _ x⟩

def du (f : A →+* R) (δ : Derivation ℤ A A) : A →+* TrivSqZeroExt R R where
  toFun x := TrivSqZeroExt.inl (f x) + TrivSqZeroExt.inr (f (δ x))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [mul_comm]
theorem dualNumberHom_fst (f : A →+* R) (δ : Derivation ℤ A A) (x) : (du f δ x).fst = f x := by simp [du]
theorem dualNumberHom_snd (f : A →+* R) (δ : Derivation ℤ A A) (x) : (du f δ x).snd = f (δ x) := by simp [du]

variable {X : Dat A n g κ} {H : A} {ρ : X.L →+* Λ}
section
variable {π : A →+* R} {j : Λ →+* R} {v : R} {ι : R →+* E} (hP : Pre q X H ρ π j v) (hC : Cmp q ι)
include hP hC

theorem der_ext (δ : Derivation ℤ A A) (D : Derivation ℤ Λ Λ) (h : ∀ x : X.L, π (δ x) = j (D (ρ x))) :
    ∃ F : Derivation ℤ E E, (∀ x, F (ι (π x)) = ι (π (δ x))) ∧ (∀ x, F (ι (j x)) = ι (j (D x))) ∧ ∀ y, ‖F y‖ ≤ ‖y‖ := by
  obtain ⟨F, h1, h2⟩ := hP.up _ (du π δ) (du j D) (fun x => TrivSqZeroExt.ext (by rw [dualNumberHom_fst, dualNumberHom_fst, hP.agr]) (by rw [dualNumberHom_snd, dualNumberHom_snd, h]))
    (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (isUnit_iff_exists_inv'.2 ⟨v, by rw [dualNumberHom_fst, hP.inv]⟩))
  have h3 : ∀ x, (F x).fst = x := hP.gen (((TrivSqZeroExt.fstHom R R R).toRingHom.comp F).eqLocus (RingHom.id R))
    (fun x => (congrArg TrivSqZeroExt.fst (h1 x)).trans (dualNumberHom_fst _ _ _)) (fun x => (congrArg TrivSqZeroExt.fst (h2 x)).trans (dualNumberHom_fst _ _ _)) (by
      have h4 := congrArg (fun x => (F x).fst) hP.inv
      simp only [map_mul, map_one, h1, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_one, dualNumberHom_fst] at h4
      have h5 : (F v).fst * π H = 1 := h4
      change (F v).fst = v
      linear_combination v * h5 - (F v).fst * hP.inv)
  obtain ⟨G, h4, h5⟩ := hC.ext_der (AddMonoidHom.mk' (fun x => (F x).snd) fun x y => by simp) fun x y => by simp [h3, mul_comm]
  exact ⟨G, fun x => (h4 _).trans (congrArg ι ((congrArg TrivSqZeroExt.snd (h1 x)).trans (dualNumberHom_snd _ _ _))),
    fun x => (h4 _).trans (congrArg ι ((congrArg TrivSqZeroExt.snd (h2 x)).trans (dualNumberHom_snd _ _ _))), h5⟩

omit [IsUltrametricDist E] [CompleteSpace E] in
theorem der_zero (δ : Derivation ℤ E E) (hc : Continuous δ) (h1 : ∀ x, δ (ι (π x)) = 0) (h2 : ∀ x, δ (ι (j x)) = 0) (y : E) : δ y = 0 := by
  refine hC.ind (P := fun y => δ y = 0) (isClosed_eq hc continuous_const) (fun x => ?_) (fun y hy => ?_) y
  · exact hP.gen ((derivationKernel₂ fun _ : Unit => δ).comap ι) (fun x _ => h1 x) (fun x _ => h2 x)
      (inv_mem_derivationKernel _ (x := ι (π H)) (by rw [← map_mul, hP.inv, map_one]) fun _ => h1 H) x ()
  · rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at hy
    exact eq_of_natCast_mul_eq (q := q) (by rw [hy, mul_zero])

omit [CompleteSpace E] in
theorem exists_ringHom_topologicalClosure_extend (S : Subring A) (h1 : X.L ≤ S) (h2 : ∀ x : A, q * x ∈ S → x ∈ S) (B : Subring E) (hB : B = (S.map π ⊔ j.range).map ι) :
    AdicSubringCondition q B ∧ ∀ (m : ℕ) (M : Type) [CommRing M] (f : S →+* M) (f' : Λ →+* M), (q : M) ^ m = 0 → (∀ (x : X.L) h, f ⟨x, h⟩ = f' (ρ x)) →
      ∃ F : B.topologicalClosure →+* M, (∀ (x : S) h, F ⟨ι (π x), h⟩ = f x) ∧ ∀ x h, F ⟨ι (j x), h⟩ = f' x := by
  obtain ⟨T, _, τ, a, b, ha, hb, hr, hd, hu⟩ := hP.sub S h1 h2
  rw [← hr, RingHom.map_range] at hB
  subst hB
  have hd' : ∀ t, ‖(ι.comp τ) t‖ < 1 → (q : T) ∣ t := fun t ht => hd t (hC.lt _ ht)
  have pr : AdicSubringCondition q (ι.comp τ).range := by
    constructor
    · rintro _ ⟨t, rfl⟩
      exact hC.le _
    · rintro _ ⟨t, rfl⟩ ht
      obtain ⟨t', rfl⟩ := hd' t ht
      exact ⟨_, ⟨t', rfl⟩, by rw [map_mul, map_natCast]⟩
  refine ⟨pr, fun m M _ f f' hm hf => ?_⟩
  obtain ⟨F, h3, h4⟩ := hu M f f' hf
  let τ' : T →+* (ι.comp τ).range.topologicalClosure := (ι.comp τ).codRestrict _ fun t => Subring.le_topologicalClosure _ ⟨t, rfl⟩
  let I : Ideal (ι.comp τ).range.topologicalClosure := Ideal.span {(q : (ι.comp τ).range.topologicalClosure) ^ m}
  obtain ⟨G, hG⟩ := lift_surj ((Ideal.Quotient.mk I).comp τ') (fun z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := near_of_cl x.2 (pow_pos (qi0 (q := q)) m)
    exact ⟨t, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (pr.sat.divp hC.dis m (x - τ' t) ht.le))).symm⟩) F fun t ht => by
    have h5 := le_of_dvd (q := q) (ι.comp τ).range.topologicalClosure.subtype (fun x => pr.sat.2.1 x.1 x.2) (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ht))
    obtain ⟨t', rfl⟩ := dvd_pow_of (ι.comp τ) hd' m t h5
    rw [map_mul, map_pow, map_natCast, hm, zero_mul]
  refine ⟨G.comp (Ideal.Quotient.mk I), fun x h => ?_, fun x h => ?_⟩
  · rw [← h3, ← hG]
    exact congrArg (fun z => G (Ideal.Quotient.mk I z)) (Subtype.ext (congrArg ι (ha x).symm))
  · rw [← h4, ← hG]
    exact congrArg (fun z => G (Ideal.Quotient.mk I z)) (Subtype.ext (congrArg ι (hb x).symm))

omit [CompleteSpace E] [IsUltrametricDist E] [NormedAlgebra ℚ_[q] E] [Fact q.Prime] in
theorem j_div (h2 : ∀ x : A, q * x ∈ X.L → x ∈ X.L) (x : Λ) (hx : ‖(ι.comp j) x‖ < 1) : (q : Λ) ∣ x := by
  obtain ⟨T, _, τ, a, b, -, hb, -, hd, hu⟩ := hP.sub X.L le_rfl h2
  obtain ⟨F, -, h4⟩ := hu Λ ρ (RingHom.id Λ) fun _ _ => rfl
  simpa [h4] using map_dvd F (hd (b x) (by rw [hb]; exact hC.lt _ hx))
end

structure Mid (q : ℕ) [Fact q.Prime] (X : Dat A n g κ) (H : A) (ρ : X.L →+* Λ) (D₀ : Fin n → Derivation ℤ Λ Λ) (π : A →+* E) (j : Λ →+* E) (v : E)
    (R : Subring E) (d : Fin (g + g) → Derivation ℤ E E) (D : Fin n → Derivation ℤ E E) : Prop where
  dis : Dis q E
  one : ‖(1 : E)‖ = 1
  agr : ∀ x : X.L, π x = j (ρ x)
  inv : v * π H = 1
  pr : AdicSubringCondition q R
  gen : ∀ S : Subring E, (∀ x, π x ∈ S) → (∀ x, j x ∈ S) → v ∈ S → R ≤ S
  mem : (∀ x, π x ∈ R) ∧ (∀ x, j x ∈ R) ∧ v ∈ R
  den : ∀ x, ‖x‖ ≤ 1 → x ∈ R.topologicalClosure
  zero : ∀ δ : Derivation ℤ E E, Continuous δ → (∀ x, δ (π x) = 0) → (∀ x, δ (j x) = 0) → ∀ y, δ y = 0
  hd : ∀ s, (∀ x, d s (π x) = π (X.d s x)) ∧ (∀ x, d s (j x) = 0) ∧ ∀ y, ‖d s y‖ ≤ ‖y‖
  hD : ∀ s, (∀ x, D s (π x) = π (X.D s x)) ∧ (∀ x, D s (j x) = j (D₀ s x)) ∧ ∀ y, ‖D s y‖ ≤ ‖y‖
  inj : Function.Injective j
  satL : Sat q j.range
  prB : ∀ s, s.Nonempty → AdicSubringCondition q (chB j.range (fun a b => π (X.u a b)) s)
  nc : NormedCohomologyCondition j.range (fun s => (chB j.range (fun a b => π (X.u a b)) s).topologicalClosure) fun i k => π (X.ph i k)
  univ : ∀ n' (Z : Amb q n' g κ) (f : A →+* Z.A) (f' : Λ →+* Z.A), (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖f' x‖ ≤ 1) → (∀ x : X.L, f x = f' (ρ x)) →
    (∃ v, ‖v‖ ≤ 1 ∧ v * f H = 1) → ∃ F : E →+* Z.A, (∀ x, ‖F x‖ ≤ ‖x‖) ∧ F.comp π = f ∧ ∀ x, F (j x) = f' x
  chart : ∀ i (m : ℕ) (M : Type) [CommRing M] (f : X.B {i} →+* M) (f' : Λ →+* M), (q : M) ^ m = 0 → (∀ (x : X.L) h, f ⟨x, h⟩ = f' (ρ x)) →
    ∃ F : (chB j.range (fun a b => π (X.u a b)) {i}).topologicalClosure →+* M, (∀ (x : X.B {i}) h, F ⟨π x, h⟩ = f x) ∧ ∀ x h, F ⟨j x, h⟩ = f' x

theorem exists_mid {π : A →+* R} {j : Λ →+* R} {v : R} {ι : R →+* E} (hP : Pre q X H ρ π j v) (hC : Cmp q ι)
    (hG : X.Gen) (hR : X.Rules) (hT : X.Tf q) [IsAdicComplete (Ideal.span {(q : Λ)}) Λ] [Nontrivial Λ] (D₀ : Fin n → Derivation ℤ Λ Λ)
    (hD : ∀ ν (x : X.L) h, D₀ ν (ρ x) = ρ ⟨X.D ν x, h⟩) : ∃ d D, Mid q X H ρ D₀ (ι.comp π) (ι.comp j) (ι v) ι.range d D := by
  choose d hd using fun s => der_ext hP hC (X.d s) 0 fun x => by simp [hR.base.1 s x x.2]
  choose D hD' using fun s => der_ext hP hC (X.D s) (D₀ s) fun x => by rw [hD s x ((hR.base.2 s).1 x x.2), ← hP.agr]
  have jd := j_div hP hC hT.2.1
  have inj := injective_of_isAdicComplete _ jd
  have hB : ∀ s, chB (ι.comp j).range (fun a b => (ι.comp π) (X.u a b)) s = ((X.B s).map π ⊔ j.range).map ι := fun s => by
    rw [Subring.map_sup, Subring.map_map, RingHom.map_range, (hG.1 s).1]
    exact (chB_map (ι.comp π) X.L (ι.comp j).range (fun x hx => ⟨ρ ⟨x, hx⟩, congrArg ι (hP.agr ⟨x, hx⟩).symm⟩) _ _).symm
  have o : ‖(1 : E)‖ ≤ 1 := by simpa using hC.le 1
  refine ⟨d, D, hC.dis, le_antisymm o ?_, fun x => congrArg ι (hP.agr x), by rw [RingHom.comp_apply, ← map_mul, hP.inv, map_one], ⟨?_, ?_⟩,
    fun S h1 h2 h3 => ?_, ⟨fun x => ⟨_, rfl⟩, fun x => ⟨_, rfl⟩, _, rfl⟩, fun x hx => cl_of_near fun ε hε => ?_, der_zero hP hC,
    fun s => ⟨(hd s).1, fun x => by simpa using (hd s).2.1 x, (hd s).2.2⟩, hD', inj, ?_,
    fun s hs => (exists_ringHom_topologicalClosure_extend hP hC _ (baseRing_le_chartRing_of_gen hG s) (fun x => hT.2.2.1 s x hs) _ (hB s)).1, ?_, fun n' Z f f' h1 h2 h3 h4 => ?_,
    fun i => (exists_ringHom_topologicalClosure_extend hP hC _ (baseRing_le_chartRing_of_gen hG _) (fun x => hT.2.2.1 _ x (Set.singleton_nonempty i)) _ (hB _)).2⟩
  · haveI : Nontrivial E := inj.nontrivial
    exact one_le_norm_one E
  · rintro _ ⟨x, rfl⟩
    exact hC.le x
  · rintro _ ⟨x, rfl⟩ hx
    obtain ⟨y, rfl⟩ := hC.lt x hx
    exact ⟨_, ⟨y, rfl⟩, by rw [map_mul, map_natCast]⟩
  · rintro _ ⟨x, rfl⟩
    exact hP.gen (S.comap ι) h1 h2 h3 x
  · obtain ⟨y, hy⟩ := hC.den x hx ε hε
    exact ⟨_, ⟨y, rfl⟩, hy⟩
  · rw [← range_closed_of_isAdicComplete (ι.comp j) (fun x => hC.le _) jd]
    refine AdicSubringCondition.sat ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact hC.le _
    · rintro _ ⟨x, rfl⟩ hx
      obtain ⟨y, rfl⟩ := jd x hx
      exact ⟨_, ⟨y, rfl⟩, by rw [map_mul, map_natCast]⟩
  · obtain ⟨R', _, p, h1, h2, h3⟩ := hP.coh
    have := normedCohomologyCondition_of_map hC p h1 h2 _ _ _ h3
    rw [RingHom.map_range] at this
    simp only [hB]
    exact this
  · obtain ⟨w, hw, h5⟩ := h4
    obtain ⟨F, h6, h7⟩ := hP.up _ f f' h3 (isUnit_iff_exists_inv'.2 ⟨w, h5⟩)
    have h8 : F v = w := by
      have := congrArg F hP.inv
      rw [map_mul, map_one, h6] at this
      linear_combination w * this - F v * h5
    obtain ⟨G, h9, h10⟩ := hC.ext_ring F (hP.gen ((ball (by simpa using h1 1)).comap F) (fun x => (h6 x ▸ h1 x : ‖F (π x)‖ ≤ 1))
      (fun x => (h7 x ▸ h2 x : ‖F (j x)‖ ≤ 1)) (h8 ▸ hw : ‖F v‖ ≤ 1))
    exact ⟨G, h10, RingHom.ext fun x => (h9 _).trans (h6 x), fun x => (h9 _).trans (h7 x)⟩

end MumfordTateTateForms.LG.LevelRing.M
