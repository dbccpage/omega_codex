import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Division.Main
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Fraction.ResidueSymbol
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel.ValuationRing
noncomputable section
open scoped Matrix
namespace ArtinSoluble.Z.K.ResidueDiscCover.Pair
open C.Rec (Disc)
open C.Rec.Symb Function
variable {p : ℕ} [Fact p.Prime] {J T R : Type} [Fintype J] [DecidableEq J] [CommRing R] {D : Disc p J T}
  {a b t w : J → R} {ρ F : R} {φ : R →+* D.int} {r : ℂ_[p]}

def GeneratedIdeal (ρ : R) (b : J → R) : Ideal R := .span (insert ρ (.range b))
theorem rho_mem : ρ ∈ GeneratedIdeal ρ b := Ideal.subset_span (.inl rfl)
theorem gen_mem (b : J → R) (j) : b j ∈ GeneratedIdeal ρ b := Ideal.subset_span (.inr ⟨j, rfl⟩)
theorem generatedIdeal_le {I : Ideal R} (h : ρ ∈ I) (k : ∀ j, b j ∈ I) : GeneratedIdeal ρ b ≤ I :=
  Ideal.span_le.2 (Set.insert_subset h (Set.range_subset_iff.2 k))
theorem map_idl_eq_idl_comp {S : Type} [CommRing S] (f : R →+* S) : (GeneratedIdeal ρ b).map f = GeneratedIdeal (f ρ) (f ∘ b) := by
  rw [GeneratedIdeal, GeneratedIdeal, Ideal.map_span, Set.image_insert_eq, Set.range_comp]
theorem mem_generatedIdeal_iff : F ∈ GeneratedIdeal ρ b ↔ Ideal.Quotient.mk (.span {ρ}) F ∈ Fr.sp (Ideal.Quotient.mk _ ∘ b) := by
  rw [← Ideal.mem_quotient_iff_mem ((Ideal.span_singleton_le_iff_mem _).2 rho_mem), map_idl_eq_idl_comp]; simp [GeneratedIdeal]

theorem exists_pow (h : ∀ j, b j ∈ (GeneratedIdeal ρ a).radical) : ∃ (N : ℕ) (C : Matrix J J R), ∀ j, ρ ∣ b j ^ (N + 1) - (C *ᵥ a) j := by
  choose n hn using h
  obtain ⟨N, hN⟩ := Finite.exists_le n
  choose u z hz e using fun j => Ideal.mem_span_insert.1 (Ideal.pow_mem_of_pow_mem _ (hn j) ((hN j).trans N.le_succ))
  choose C hC using fun j => Ideal.mem_span_range_iff_exists_fun.1 (hz j)
  exact ⟨N, .of C, fun j => by rw [e j, show (Matrix.of C *ᵥ a) j = _ from hC j]; simp⟩

theorem mem_sat {C : Matrix J J R} (h : C *ᵥ a = b) (k : ∀ j, a j ∈ (Fr.sp b).radical) (m : F * C.det ∈ Fr.sp b) : F ∈ Fr.sat a := by
  choose n k using k
  obtain ⟨r, hr⟩ := Finite.exists_le n
  obtain ⟨D, e⟩ := Fr.exists_mat (b := a ^ (r + 1)) fun j => Ideal.pow_mem_of_pow_mem _ (k j) (Nat.le_succ_of_le (hr j))
  have h1 := Fr.mul_mon_mem (a := a) (r := r) (ArtinSoluble.C.Rec.Div.det_mul_mem D b (fun j => e ▸ Fr.mem_spanRange_self _ j) m) (r + 1)
  have h2 : ((D * C).det - (Matrix.diagonal (a ^ r)).det) * Fr.mon a (fun _ => r + 1) ∈ Fr.sp (a ^ (r + (r + 1) + 1)) := by
    rw [show r + (r + 1) + 1 = (r + 1) * 2 by ring, pow_mul]
    exact ArtinSoluble.C.Rec.Div.wiebe (x := a) (y := a ^ (r + 1)) (A := D * C) (B := .diagonal (a ^ r))
      (by rw [← Matrix.mulVec_mulVec, h, e]) (by ext; simp [Matrix.mulVec_diagonal, pow_succ])
  refine ⟨r + (r + 1), ?_⟩
  convert sub_mem h1 (Ideal.mul_mem_left _ F h2) using 1
  rw [← Pi.add_def, Fr.mon_add, Matrix.det_mul, Matrix.det_diagonal]; simp only [Fr.mon, Pi.pow_apply]; ring

variable (φ) in
abbrev Sys (b : J → R) : Prop := D.IsSys fun j => (φ (b j)).1

variable (φ) in
def sy (F : R) (b : J → R) : C.Rec.M p J := D.mul (φ F).1 (D.inv fun j => (φ (b j)).1)

variable (φ r) in
def Ker (b : J → R) : Ideal R := (ann D (D.inv fun j => (φ (b j)).1) (norm_nonneg r)).comap φ
theorem mem_ker : F ∈ Ker φ r b ↔ ‖sy φ F b‖ ≤ ‖r‖ := Iff.rfl

theorem coverSymbol_mul (G : R) : sy φ (F * G) b = D.mul (φ F).1 (sy φ G b) := by
  rw [sy, map_mul]; exact mul_mul (φ F).2 (φ G).2 _
theorem coverSymbol_add (G : R) : sy φ (F + G) b = sy φ F b + sy φ G b := by
  rw [sy, map_add]; exact add_mul' (φ F).2 (φ G).2 _
theorem symbol_mul_generator_eq_zero (h : Sys φ b) (j) : sy φ (F * b j) b = 0 := by
  rw [coverSymbol_mul, sy, mul_inv' h j]; exact (mulL (φ F).2).map_zero
theorem norm_symbol_le (h : Sys φ b) {ε : ℝ} (k : ∀ x, ‖(φ F).1 x‖ ≤ ε) : ‖sy φ F b‖ ≤ ε :=
  (Disc.norm_mul_le (Disc.mem_hol (φ F).2) k _).trans
    (mul_le_of_le_one_right ((norm_nonneg _).trans (k D.nonempty.some)) (C.Rec.Symb.norm_inv_le h))

variable (φ a) in
theorem map_mat (C : Matrix J J R) : ∃ A : Matrix J J (T → ℂ_[p]), (∀ i j, A i j ∈ D.int) ∧ A.det = (φ C.det).1 ∧
    A *ᵥ (fun j => (φ (a j)).1) = fun j => (φ ((C *ᵥ a) j)).1 :=
  ⟨(D.int.subtype.comp φ).mapMatrix C, fun _ _ => (φ _).2, (RingHom.map_det _ _).symm,
    funext fun j => ((D.int.subtype.comp φ).map_mulVec C a j).symm⟩

theorem symbol_mul_det {C : Matrix J J R} (e : C *ᵥ a = b) (h : Sys φ b) : Sys φ a ∧ ∀ F, sy φ (F * C.det) b = sy φ F a := by
  obtain ⟨A, hA, d, m⟩ := map_mat a φ C
  rw [e] at m; rw [Sys, ← m] at h
  refine ⟨isSys_of_mulVec (fun _ => (φ _).2) hA h, fun F => ?_⟩
  rw [coverSymbol_mul, sy, ← d, ← m, ← inv_eq_mul_det (fun _ => (φ _).2) hA h, sy]

theorem idl_le_ker_of_sys (e : ∀ x, (φ ρ).1 x = r) (h : Sys φ b) : GeneratedIdeal ρ b ≤ Ker φ r b :=
  generatedIdeal_le (norm_symbol_le h fun x => by rw [e]) fun j => by rw [mem_ker, ← one_mul (b j), symbol_mul_generator_eq_zero h]; simp

theorem ker_pow (e : ∀ x, (φ ρ).1 x = r) (h : Sys φ t → Ker φ r t ≤ GeneratedIdeal ρ t) (N : ℕ) :
    Sys φ (t ^ (N + 1)) → Ker φ r (t ^ (N + 1)) ≤ GeneratedIdeal ρ (t ^ (N + 1)) := by
  let G (b : J → R) := Sys φ b → Ker φ r b ≤ GeneratedIdeal ρ b
  have step {b i} {u v w : R} (e : v * u = w) (s : Sys φ (update b i w)) :
      Sys φ (update b i u) ∧ ∀ F, F * v ∈ Ker φ r (update b i w) → F ∈ Ker φ r (update b i u) := by
    refine (symbol_mul_det (C := .diagonal (Pi.mulSingle i v)) (funext fun j => ?_) s).imp_right fun k F => by simp [mem_ker, ← k F]
    by_cases h : j = i <;> simp [Matrix.mulVec_diagonal, h, e]
  have mul {b i u v} (hu : G (update b i u)) (hv : G (update b i v)) : G (update b i (u * v)) := fun s F hF => by
    have le u' : GeneratedIdeal ρ (update b i u') ≤ .span {u'} ⊔ GeneratedIdeal ρ (update b i (u * v)) :=
      generatedIdeal_le (Ideal.mem_sup_right rho_mem) fun j => by
        by_cases h : j = i
        · exact Ideal.mem_sup_left (by simp [h])
        · exact Ideal.mem_sup_right (by simpa [h] using gen_mem (ρ := ρ) (update b i (u * v)) j)
    have s1 := step (mul_comm v u) s
    have s2 := step (rfl : u * v = _) s
    obtain ⟨F, x, hx, rfl⟩ := Ideal.mem_span_singleton_sup.1 (le _ (hu s1.1 (s1.2 F (Ideal.mul_mem_right _ _ hF))))
    obtain ⟨F, y, hy, rfl⟩ := Ideal.mem_span_singleton_sup.1
      (le _ (hv s2.1 (s2.2 F ((Ideal.add_mem_iff_left _ (idl_le_ker_of_sys e s hx)).1 hF))))
    rw [add_mul, mul_assoc, mul_comm v]
    exact add_mem (add_mem (Ideal.mul_mem_left _ _ (by simpa using gen_mem (ρ := ρ) (update b i (u * v)) i))
      (Ideal.mul_mem_right _ _ hy)) hx
  have pow {b} (h : G b) (i) : G (update b i (b i ^ (N + 1))) := by
    rw [← update_eq_self i b] at h
    induction N with
    | zero => rwa [pow_one]
    | succ N ih => rw [pow_succ]; exact mul ih h
  suffices ∀ s : Finset J, G (s.piecewise (t ^ (N + 1)) t) by have := this .univ; rwa [Finset.piecewise_univ] at this
  intro s
  induction s using Finset.induction_on with
  | empty => rwa [Finset.piecewise_empty]
  | insert i s hi ih =>
    have := pow ih i
    rw [Finset.piecewise_eq_of_notMem _ _ _ hi] at this
    rwa [Finset.piecewise_insert]

theorem exists_norm {K : Type} [Field K] [IsAlgClosed K] (ι : K →+* ℂ_[p]) {x y : ℝ} (h0 : 0 ≤ x) (h : x < y) :
    ∃ c, x < ‖ι c‖ ∧ ‖ι c‖ < y := by
  have y0 := h0.trans_lt h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (p_ne (p := p))) ((div_lt_one y0).2 h)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (p : K) (n := n) (Nat.pos_of_ne_zero fun e => by
    simpa [e] using hn.trans norm_p)
  have e : ‖(p : ℂ_[p])‖ = ‖ι c‖ ^ n := by rw [← norm_pow, ← map_pow, hc, map_natCast]
  have l := lt_of_pow_lt_pow_left₀ n (norm_nonneg _) (hn.trans_eq e)
  obtain ⟨m, hm⟩ := exists_zpow_btwn_of_lt_mul ((div_lt_iff₀' y0).1 l) y0 (lt_of_le_of_lt (by positivity) l)
    (lt_of_pow_lt_pow_left₀ n zero_le_one (by rw [← e, one_pow]; exact norm_p))
  exact ⟨c ^ m, by simpa using hm⟩

theorem one_le_norm_inv (P : J → D.int) (h : D.IsSys fun j => (P j).1) (k : ∀ j, ¬ IsUnit (P j)) :
    1 ≤ ‖D.inv fun j => (P j).1‖ := by
  by_contra! lt
  obtain ⟨c, c0, c1⟩ := exists_norm (RingHom.id ℂ_[p]) (norm_nonneg _) lt
  obtain ⟨g, hg, m⟩ := (h.norm_le_iff (Disc.const_mem (c := 1) trivial) c).1 (by rw [mul_const, one_smul]; exact c0.le)
  let u : D.int := ⟨_, Disc.const_mem (c := c) c1.le⟩
  have m := h.mem_span_int (sub_mem (one_mem _) (mul_mem u.2 hg)) m
  obtain ⟨x⟩ := D.nonempty
  have add {a b : ℂ_[p]} (h : ‖a‖ < 1) (k : ‖b‖ < 1) : ‖a + b‖ < 1 := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h k)
  have key f (m : f ∈ Submodule.span D.int (Set.range fun j => (P j).1)) : ‖f x‖ < 1 := by
    induction m using Submodule.span_induction with
    | mem _ h => obtain ⟨j, rfl⟩ := h; exact (le_one (P j).2 x).lt_of_ne fun e => k j ((Disc.isUnit_iff _ x).2 e)
    | zero => simp
    | add _ _ _ _ a b => exact add a b
    | smul v f _ h => exact (mul_le (le_one v.2 x) (le_refl ‖f x‖)).trans_lt h
  simpa [u, mul_comm] using add (key _ m) ((mul_le (le_one hg x) le_rfl).trans_lt c1)

variable {ι : ℂ →+* ℂ_[p]} [Algebra (complexPadicIntegers ι) R] {c : complexPadicIntegers ι}

theorem const_rad {I : Ideal R} (c0 : c ≠ 0) (h : algebraMap _ R c ∈ I) {d : complexPadicIntegers ι} (k : ‖ι d‖ < 1) : algebraMap _ R d ∈ I.radical := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (x := ‖ι c‖) (by simpa) k
  exact ⟨n, by rw [← map_pow]; exact I.mem_of_dvd (map_dvd _ (Model.dvd_iff.2 (by simpa using hn.le))) h⟩

theorem local_sat (hφ : ∀ (d : complexPadicIntegers ι) x, (φ (algebraMap _ _ d)).1 x = ι d) (c0 : c ≠ 0) (c1 : ‖ι c‖ < 1) (s : Sys φ a)
    (na : ∀ j, ¬ IsUnit (φ (a j))) (nt : ∀ j, ¬ IsUnit (φ (t j))) (rad : ∀ j, t j ∈ (GeneratedIdeal (algebraMap _ R c) a).radical)
    (gen : ∀ G : R, ∃ (u : R) (d : complexPadicIntegers ι), IsUnit u ∧ G * u - algebraMap _ _ d ∈ Fr.sp t) (hF : ‖sy φ F a‖ ≤ ‖ι c‖) :
    ∃ N : ℕ, F * ∏ j, a j ^ N ∈ GeneratedIdeal (algebraMap _ R c) (a ^ (N + 1)) := by
  set ρ := algebraMap _ R c with hρ
  obtain ⟨N, C, hC⟩ := exists_pow rad
  have gen G : ∃ d : complexPadicIntegers ι, ∀ I : Ideal R, (∀ j, t j ∈ I) → (G ∈ I ↔ algebraMap _ _ d ∈ I) := by
    obtain ⟨u, d, hu, m⟩ := gen G
    exact ⟨d, fun I h => by rw [← I.add_mem_iff_right (b := algebraMap _ _ d) (Fr.spanRange_le h m), sub_add_cancel, I.mul_unit_mem_iff_mem hu]⟩
  have rad' j : a j ∈ (GeneratedIdeal ρ (t ^ (N + 1))).radical := by
    obtain ⟨d, hd⟩ := gen (a j)
    refine (hd (GeneratedIdeal ρ (t ^ (N + 1))).radical fun j => ⟨N + 1, gen_mem (t ^ (N + 1)) j⟩).2 (const_rad c0 rho_mem (lt_of_le_of_ne d.2 fun e => ?_))
    exact (hd ((IsLocalRing.maximalIdeal _).comap φ) nt).1 (na j) ((Disc.isUnit_iff _ D.nonempty.some).2 (by rwa [hφ]))
  have s' : Sys φ (t ^ (N + 1)) := by
    refine isSys_of_radical _ ((radical_int _ s).trans (Ideal.radical_le_radical_iff.2
      (sysIdeal_le (Ideal.le_radical (p_mem _)) fun j => ?_)))
    rw [← Ideal.mem_comap, Ideal.comap_radical]
    refine Ideal.radical_le_radical_iff.2 (generatedIdeal_le (const_rad (c := p) (by simp [(Fact.out : p.Prime).ne_zero]) ?_ c1)
      fun j => Ideal.le_radical ?_) (rad' j)
    · rw [Ideal.mem_comap, map_natCast, map_natCast]; exact p_mem _
    · exact self_mem (fun j => φ ((t ^ (N + 1)) j)) j
  have m : F * C.det ∈ GeneratedIdeal ρ (t ^ (N + 1)) := by
    refine ker_pow (hφ c) (fun st G hG => ?_) N s' ?_
    · obtain ⟨d, hd⟩ := gen G
      rw [hd _ fun j => idl_le_ker_of_sys (hφ c) st (gen_mem t j), mem_ker, sy, funext (hφ d), mul_const] at hG
      refine (hd _ (gen_mem t)).2 (Ideal.mem_of_dvd _ (map_dvd _ (Model.dvd_iff.2 ?_)) rho_mem)
      exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_norm_inv _ st nt)).trans ((norm_smul _ _).ge.trans hG)
    obtain ⟨A, hA, d, m⟩ := map_mat a φ C
    have := norm_mul_sub (φ F).2 (inv_close (ε := ‖ι c‖) s s' hA (by simpa) fun j x => by
      obtain ⟨u, e⟩ := hC j
      have := congrArg (fun g => (φ g).1 x) (e.trans (mul_comm _ _))
      simp only [map_sub, map_mul] at this
      rw [m]
      exact (congrArg norm this).trans_le (mul_le (le_one (φ u).2 x) (congrArg norm (hφ c x)).le))
    have := ultra_sub hF this
    rw [sy, sub_sub_cancel, d] at this
    rwa [mem_ker, coverSymbol_mul]
  let q := Ideal.Quotient.mk (.span {ρ})
  obtain ⟨n, hn⟩ := mem_sat (F := q F) (C := q.mapMatrix C) (a := q ∘ a) (b := q ∘ (t ^ (N + 1)))
    (funext fun j => ((Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hC j))).trans (q.map_mulVec C a j)).symm)
    (fun j => (rad' j).imp fun n h => mem_generatedIdeal_iff.1 h) (by rw [← q.map_det]; exact mem_generatedIdeal_iff.1 m)
  exact ⟨n, mem_generatedIdeal_iff.2 (by rw [map_mul, map_prod]; exact hn)⟩

theorem prime_sat (hφ : ∀ (d : complexPadicIntegers ι) x, (φ (algebraMap _ _ d)).1 x = ι d) (c0 : c ≠ 0) (c1 : ‖ι c‖ < 1) (s : Sys φ a)
    (P : Ideal R) [P.IsPrime] (hP : ∀ G, IsUnit (φ G) ↔ G ∉ P) (min : P ∈ (GeneratedIdeal (algebraMap _ R c) a).minimalPrimes)
    (nt : ∀ j, t j ∈ P) (gen : ∀ G : R, ∃ d : complexPadicIntegers ι, ∃ u ∉ P, u * (G - algebraMap _ _ d) ∈ Fr.sp t) (hF : ‖sy φ F a‖ ≤ ‖ι c‖) :
    ∃ N : ℕ, ∃ u ∉ P, u * (F * ∏ j, a j ^ N) ∈ GeneratedIdeal (algebraMap _ R c) (a ^ (N + 1)) := by
  obtain ⟨S, _, _, _, _, _⟩ : ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra (complexPadicIntegers ι) S),
      (∀ d : complexPadicIntegers ι, algebraMap _ S d = algebraMap R S (algebraMap _ _ d)) ∧ IsLocalization.AtPrime S P :=
    ⟨Localization.AtPrime P, inferInstance, inferInstance, inferInstance, fun _ => rfl, inferInstance⟩
  rename_i tw _
  obtain ⟨ψ, e⟩ : ∃ ψ : S →+* D.int, ∀ G, ψ (algebraMap _ _ G) = φ G :=
    ⟨_, IsLocalization.lift_eq (M := P.primeCompl) fun u => (hP u).2 u.2⟩
  have mem := IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl S
  obtain ⟨N, h⟩ := local_sat (φ := ψ) (a := algebraMap R S ∘ a) (t := algebraMap R S ∘ t) (F := algebraMap _ _ F)
    (by simpa only [tw, e] using hφ) c0 c1 (by simpa only [Sys, comp, e] using s)
    (fun j => by rw [comp, e, hP, not_not]; exact min.1.2 (gen_mem a j)) (fun j => by rw [comp, e, hP, not_not]; exact nt j)
    (fun j => by
      rw [tw, ← map_idl_eq_idl_comp, IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes S P _ min]
      exact Ideal.mem_map_of_mem _ (nt j))
    (fun G => by
      obtain ⟨⟨G, u⟩, h⟩ := IsLocalization.surj P.primeCompl G
      obtain ⟨d, hd⟩ := gen G
      refine ⟨_, d, IsLocalization.map_units S u, ?_⟩
      rwa [h, tw, ← map_sub, Fr.sp, Set.range_comp, ← Ideal.map_span, mem])
    (by simpa only [sy, comp, e] using hF)
  exact ⟨N, (mem _ _).1 (by simpa [map_idl_eq_idl_comp, tw, comp_def, Pi.pow_def] using h)⟩

end ArtinSoluble.Z.K.ResidueDiscCover.Pair
