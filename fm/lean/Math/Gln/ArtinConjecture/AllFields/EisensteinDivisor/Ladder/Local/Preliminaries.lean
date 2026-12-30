import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Local.Maps
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinLadder.Lo
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R R' Ω : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing R']
  [Field Ω] {n : ℕ} {S : F.Lev} {Th : Theory E O} {x : Pt O (S.Tor (n + 1)) R} {t : Fin n → R} {y : F.G → Mat n R}

variable (x t y) in
structure Pre : Prop where
  mul : ∀ g h, y (g * h) = triangularAlgebraMul t (y g) (y h)
  ker : ∀ g : F.G, ↑g ∈ pKer S → y g = 1
  flag : ∀ {v : F.Prime}, Wild v → HasFlag (fun g : Dec v => Ot.of t (y g)) fun i g => locChr x v (side (up v) i) g
  tri : ∀ v ∈ S.primes, ∀ s, (Wild v → up v = s) → ∃ k, IsUni (!s) k ∧ ∀ g ∈ Dec v, Tri t s k (y g) fun i => locChr x v i g

theorem minor_eq {s} {z : Mat n R} {a : S.H} (h : z ∈ tri n R s) (d : ∀ i, z i i = x.chr (S.emb i a)) (j) :
    minor t j z = x.chr (tl S j a) := by
  rw [minor_tri t h, chr_tl_eq_prod]
  exact Finset.prod_congr (by ext i; rw [Finset.mem_filter, Finset.mem_Ici]; exact and_iff_right (Finset.mem_univ i)) fun i _ => d i

theorem Pre.global (h : Pre x t y) (f : R →+* R') (m : Mat n R → R) (one : m 1 = 1) (mul : ∀ a b, f (m (triangularAlgebraMul t a b)) = f (m a) * f (m b))
    (φ : S.H →* S.Tor (n + 1)) (hφ : ∀ s a, ∀ z ∈ Gal.tri n R s, (∀ i, z i i = x.chr (S.emb i a)) → m z = x.chr (φ a)) {a g}
    (e : S.art a = S.toCl g) : f (m (y g)) = f (x.chr (φ a)) := by
  have ker : ∀ g : F.G, ↑g ∈ pKer S → f (m (y g)) = 1 := fun g hg => by rw [h.ker g hg, one, map_one]
  refine eq_of_local ⟨⟨fun g => f (m (y g)), ker 1 (one_mem _)⟩, fun a b => by simp only [h.mul, mul]⟩ ker
    (f.toMonoidHom.comp ((Units.coeHom R).comp (x.chr.comp φ))) (fun v hv g hg => ?_) e
  obtain ⟨k, hk, H⟩ := h.tri v hv _ fun _ => rfl
  have := congrArg f (hφ _ (S.loc v.place g) _ (H g hg).1 (H g hg).2)
  rwa [mul, mul, mul_right_comm, ← mul _ k, omul_uinv_eq_one hk, one, map_one, one_mul] at this

theorem Pre.dvd (h : Pre x t y) {a g} (e : S.art a = S.toCl g) (j) : t j ∣ minor t j (y g) - x.chr (tl S j a) :=
  Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (h.global _ (minor t j) (minor_one t j) (fun a b => by simp [minor_algebraMul_eq_mul_add_defect]) (tl S j)
    (fun _ _ _ h d => minor_eq h d j) e))

theorem Pre.dvd_U (h : Pre x t y) {a} (ha : a ∈ S.U) (j) : t j ∣ (x.chr (tl S j a) : R) - 1 := by
  have := h.dvd (a := a) (g := 1) (by rw [map_one]; exact ha) j
  rwa [h.ker 1 (one_mem _), minor_one, dvd_sub_comm] at this

theorem Pre.diag (h : Pre x t y) (hU : S.HasSplitArtinAndInjectiveUnits) (g i) : y g i i - x.chr (S.glob i (S.toCl g)) ∈ Ideal.span (Set.range t) :=
  Ideal.Quotient.eq.1 (h.global _ (fun z => z i i) (Matrix.one_apply_eq i)
    (fun a b => map_omul_diag₂ _ (funext fun j => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self (f := t) j))) a b i) (S.emb i).toMonoidHom
    (fun _ _ _ _ d => d i) (hU.artin_section _))

variable [IsLocalRing R] [IsDomain R]

theorem pre_of_generic [Algebra R Ω] [CharZero Ω] {ρ : F.G →* Mat n Ω} (G : IsGeneric Th x (algebraMap R Ω) ρ)
    (inj : Function.Injective (algebraMap R Ω)) (hU : S.HasSplitArtinAndInjectiveUnits) (hc : IsChainPt x.centre) (ht : ∀ j, t j ∈ maximalIdeal R ∧ t j ≠ 0)
    (res : ∀ g i, residue R (y g i i) = residualChar x i g) (c : Mat n Ω ≃ₐ[Ω] Mat n Ω) (e : ∀ g, c ((toMat t (y g)).map (algebraMap R Ω)) = ρ g) :
    Pre x t y ∧ ∀ i k, IsCoeff R ρ fun g => y g i k := by
  obtain ⟨θ, θi, e⟩ : ∃ θ : Ot t →ₐ[R] Mat n Ω, Function.Injective θ ∧ ∀ g, θ (Ot.of t (y g)) = ρ g :=
    ⟨(c.toAlgHom.restrictScalars R).comp ((Algebra.ofId R Ω).mapMatrix.comp (Ot.mat t)),
      c.injective.comp ((Matrix.map_injective inj).comp (toMat_injective t fun j => mem_nonZeroDivisors_of_ne_zero (ht j).2)), e⟩
  have mul : ∀ g h, y (g * h) = triangularAlgebraMul t (y g) (y h) := fun g h => (Ot.of t).injective (θi (by simp [e]))
  have ker : ∀ g : F.G, ↑g ∈ pKer S → y g = 1 := fun g hg => (Ot.of t).injective (θi (by simp [e, G.ker g hg]))
  refine ⟨⟨mul, ker, fun w => flag_comap (G.flag _ w) θ.toRingHom θi (fun g => e g) fun _ _ => θ.commutes _,
    fun v hv s hs => ?_⟩, fun i k z hz => ?_⟩
  · obtain ⟨k, hk, H⟩ := HasFlag.exists_uni (up := s) ht ⟨⟨fun g : Dec v => Ot.of t (y g), ker 1 (one_mem _)⟩, fun a b => mul a b⟩ (localChar x v)
      (flag_comap (generic_flag G inj hU hc hv hs) θ.toRingHom θi (fun g => e g) fun _ _ => θ.commutes _)
      (fun i g => Ideal.Quotient.eq.1 ((res g i).trans (res_localChar hU hc.seed hv i g).symm))
      (by simpa only [res_localChar hU hc.seed hv] using exists_distinct hc hv)
    refine ⟨k, hk, fun g hg => ?_⟩
    obtain ⟨z, h1, h2, (h3 : triangularAlgebraMul t (y g) k = triangularAlgebraMul t k z)⟩ := H ⟨g, hg⟩
    rw [Tri, orderMul_assoc, h3, ← orderMul_assoc, omul_uinv_eq_one hk, one_orderMul]
    exact ⟨h1, h2⟩
  · have : (z.sum fun g c => c • y g) = 0 := (Ot.of t).injective (θi (by simpa [map_finsuppSum, e] using hz))
    simpa [Finsupp.sum, Matrix.sum_apply] using congrFun₂ this i k

theorem Pre.associated (h : Pre x t y) (P : Th.ComplexesTheorems) (hS : S.Large) (hx : IsSheet Th x) (ht : ∀ j, t j ∈ maximalIdeal R) {a : Fin n → S.H}
    (ha : ∀ j, S.IsChartUnit x.centre j.succ (a j)) (j) : Associated ((x.chr (tl S j (a j)) : R) - 1) (t j) := by
  obtain ⟨u, e⟩ := h.dvd_U (ha j).1 j
  rw [e]
  exact associated_mul_unit_left _ _ (by_contra fun c => not_mem_sq P hS hx ha j (by rw [e, sq]; exact Ideal.mul_mem_mul (ht j) c))

theorem t_mem {R : Type} [CommRing R] [IsLocalRing R] {x : Pt O (S.Tor (n + 1)) R} {t y} (h : IsOrderRepresentation Th x t y) (hs : S.IsSeedPt x.centre) (j) :
    t j ∈ maximalIdeal R := Ideal.map_le_iff_le_comap.2 hs.eis_le (fam_le_eis x j ((h.t_eq j).le (Ideal.mem_span_singleton_self _)))

theorem pre_of_isOrderRepresentation [CharZero R] (h : IsOrderRepresentation Th x t y) (hU : S.HasSplitArtinAndInjectiveUnits) (hc : IsChainPt x.centre) (ht : ∀ j, t j ≠ 0) : Pre x t y := by
  have inj := IsFractionRing.injective R (FractionRing R)
  obtain ⟨ρ, e, G⟩ := exists_isGeneric_of_isOrderRepresentation h _ fun j => (map_ne_zero_iff _ inj).2 (ht j)
  exact (pre_of_generic G inj hU hc (fun j => ⟨t_mem h hc.seed j, ht j⟩)
    (fun g i => Ideal.Quotient.eq.2 (Ideal.span_le.2 (Set.range_subset_iff.2 (t_mem h hc.seed)) (h.diag g i))) .refl fun g => (e g).symm).1

variable [IsNoetherianRing R]

theorem cont_e (h : IsOrderRepresentation Th x t y) {j} (ht : t j ≠ 0) {e : F.G → R}
    (he : ∀ g, minor t j (y g) - x.chr (tl S j (S.sec (S.toCl g))) = t j * e g) (f : R →+* R') {k : ℕ}
    (hk : S.eis O _ ^ k ≤ RingHom.ker (x.map f)) : letI := (x.map f).toAlgebra; IsCont (S.𝔸 O (n + 1)) fun g => f (e g) := by
  obtain ⟨m, hm⟩ := artinRees ((S.eis O _).map x) ht k
  obtain ⟨Q, _, q, hq⟩ : ∃ (Q : Type) (_ : CommRing Q) (q : R →+* Q), RingHom.ker q = (S.eis O _).map x ^ m := ⟨_, _, _, Ideal.mk_ker⟩
  have cy := h.cont q m (by rw [Pt.map, ← RingHom.comap_ker, hq, ← Ideal.map_pow]; exact Ideal.le_comap_map)
  rw [Pt.map, ← RingHom.comap_ker, ← Ideal.map_le_iff_le_comap, Ideal.map_pow] at hk
  let _ := x.toAlgebra
  let _ := (x.map f).toAlgebra
  let _ := (x.map q).toAlgebra
  have : CA.IsCNL (S.𝔸 O (n + 1)) := {}
  refine isCont_factor (A := S.𝔸 O (n + 1)) (AlgHom.toLinearMap ⟨q, fun _ => rfl⟩ ∘ₗ LinearMap.mulLeft _ (t j))
    (AlgHom.toLinearMap ⟨f, fun _ => rfl⟩) (fun r hr => hk (hm r (hq.le hr))) e ?_
  change IsCont _ fun g => q (t j * e g)
  simp only [← he, RingHom.map_sub, map_minor]
  have c : Continuous (tl S j) := continuous_pi fun i => (S.part _).continuous
  exact .sub (.det fun i l => (IsCont.const _).mul (cy i l))
    (((isCont_of (O := O)).comp (c.comp (S.sec.comp S.toCl).continuous)).algebraMap Q)

theorem exists_point_of_local_flags (h : IsOrderRepresentation Th x t y) (pre : Pre x t y) (hU : S.HasSplitArtinAndInjectiveUnits) (ht : ∀ j, t j ≠ 0) (tor : tors O _ ≤ RingHom.ker x) :
    ∃ (e : F.G → Fin n → R) (k : F.Prime → Mat n R),
      (∀ v, Wild v → ∀ g ∈ Dec v, Tri t (up v) (k v) (y g) fun i => locChr x v i g) ∧ ∀ {R' : Type} [CommRing R'] (f : R →+* R') (m : ℕ),
      S.eis O _ ^ m ≤ RingHom.ker (x.map f) →
      letI := (x.map f).toAlgebra; IsFlagged S (S.𝔸 O (n + 1)) (GPt.map ⟨t, fun g => ⟨y g, e g⟩, k, 0⟩ f) := by
  choose e he using fun g => pre.dvd (hU.artin_section (S.toCl g))
  have : ∀ v : F.Prime, ∃ k, IsUni (!up v) k ∧ (¬ Wild v → k = 1) ∧ (Wild v → ∀ g ∈ Dec v, Tri t (up v) k (y g) fun i => locChr x v i g) := by
    intro v
    by_cases w : Wild v
    · exact (pre.tri v (w.mem S) _ fun _ => rfl).imp fun k h => ⟨h.1, fun c => (c w).elim, fun _ => h.2⟩
    · exact ⟨1, ⟨fun i l o => Matrix.one_apply_ne (by rintro rfl; simp [Out] at o), Matrix.one_apply_eq⟩, fun _ => rfl, fun c => (w c).elim⟩
  choose k k1 k2 k3 using this
  refine ⟨e, k, k3, fun {R'} _ f m hm => ?_⟩
  have ea : ∀ g j, El.a t ⟨y g, e g⟩ j = x.chr (tl S j (S.sec (S.toCl g))) := fun g j => by simp only [El.a, ← he, sub_sub_cancel]
  have ker : ∀ g : F.G, ↑g ∈ pKer S → El.map f ⟨y g, e g⟩ = 1 := fun g hg => by
    rw [El.ext_a t ht (g := ⟨y g, e g⟩) (h := 1) (h.ker g hg) fun j => by rw [ea, toCl_pKer hg]; simp, El.map_one]
  let _ := (x.map f).toAlgebra
  refine ⟨ker 1 (one_mem _), fun a b => ?_, h.cont f m hm, fun j => cont_e h (ht j) (fun g => he g j) f hm,
    fun g ⟨w, hw, hg⟩ => ker g (inertia_le_pKer hw ⟨hg, g.2⟩), fun v => uni_map (k1 v) f, fun v w => by simp [k2 v w],
    fun v w g hg => ((k3 v w g hg).map f).1, fun v w g hg => ?_⟩
  · refine (congrArg (El.map f) ?_).trans (map_groupMul t f ⟨y a, e a⟩ ⟨y b, e b⟩)
    exact El.ext_a t ht (h.mul a b) fun j => by simp only [a_groupMul, ea, map_mul, Units.val_mul]
  have fo : IsOfFinOrder (S.loc v.place g) := by rw [loc_place]; exact (S.incl v).toMonoidHom.isOfFinOrder hg.2
  have one : ∀ φ : S.H →* S.Tor (n + 1), (x.chr (φ (S.loc v.place g)) : R) = 1 := fun φ =>
    congrArg Units.val (x.augIdeal_le_ker.1 tor _ (φ.isOfFinOrder fo))
  have T := k3 v w g hg.1
  refine ⟨fun i => ((T.map f).2 i).trans ((congrArg f (one (S.emb i).toMonoidHom)).trans f.map_one), funext fun j => ?_⟩
  have h1 := congrFun ((k1 v).a_unipotentConj t ⟨y g, e g⟩) j
  rw [ea, ← S.artin_loc (S.mem_primes.1 (w.mem S)) g hg.1] at h1
  replace h1 := h1.trans ((one ((tl S j).comp (S.sec.comp S.art).toMonoidHom)).trans
    ((minor_eq (t := t) (x := x) (a := S.loc v.place g) T.1 T.2 j).trans (one _)).symm)
  rw [GPt.loc_map]
  exact (congrArg f ((mul_eq_zero.1 (sub_eq_self.1 h1)).resolve_left (ht j))).trans f.map_zero
end ArtinAllFields.EisensteinLadder.Lo
