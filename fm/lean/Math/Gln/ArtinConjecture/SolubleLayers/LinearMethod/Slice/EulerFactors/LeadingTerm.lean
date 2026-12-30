import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.EulerFactors

noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceEulerFactors
open Function KuriharaNumbers Expansion
open G (deg Distinct)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O ι κ : Type} [CommRing O]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {M : Meas X} {y : Gen X} {η : 𝔾 p → y.V.O} {W : ι → PlaceAboveAuxiliaryPrime D} {L : Fld D} {b : Bool}

theorem prime_eq {U : Subgroup (𝔾 p)} {v w : Place p} (h : v ∈ w.prime U) : v.prime U = w.prime U := by
  obtain ⟨g, hg, rfl⟩ := h
  exact Set.ext fun _ => ⟨fun ⟨a, m, e⟩ => ⟨_, mul_mem m hg, by rwa [mul_smul]⟩, fun ⟨a, m, e⟩ => ⟨_, mul_mem m (inv_mem hg), by rwa [mul_smul, inv_smul_smul]⟩⟩

theorem exists_tame {𝒞} (rich : System.IsRichPrimeClass L.U.toSubgroup 𝒞) (T : KuriharaLevel L.U) {Q : ι → Marked p} (deep : ∀ i, (Q i).IsDeep L.U)
    (mem : ∀ i, (Q i).w ∈ T.S) (d : Distinct L.U fun i => (Q i).w) : ∃ (A : _) (hA : IsPrimeSet L.U.toSubgroup A), IsTame ⟨_, T.level.union hA⟩ Q ∧
      ∀ w ∈ A, ∃ q : Marked p, q.IsDeep L.U ∧ q.w ∉ T.S ∧ w ∈ q.w.prime L.U ∧ 𝒞 q := by
  obtain ⟨T₀, h0, rich⟩ := rich
  obtain ⟨A, h1, h2, onto⟩ := Aux.exists_onto D.p_ne_two (D.K_complex.mono L.le_K) (T.level.union h0.toIsPrimeSet) rich
  refine ⟨A, h1.primeSet, ?_, fun w hw => ?_⟩
  swap
  · obtain ⟨q, q1, q2, q3, q4, ⟨a, a1, -, a3⟩, -⟩ := h1.frob w hw
    have n : q.w ∉ T.S ∪ T₀ := by simpa only [one_smul] using h1.avoid _ q1 1
    exact ⟨q, ⟨q3, h2 _ q1⟩, n ∘ .inl, q2, a1 q ⟨q3, h2 _ q1⟩ q4 (n ∘ .inr) (ramKer_mono le_rfl Set.subset_union_right a3)⟩
  choose c c1 c2 _ using fun i => (deep i).exists_coords
  let δ (a k : ι ⊕ ι) : ℤ_[p] := (Pi.single a 1 : ι ⊕ ι → ℤ_[p]) k
  have lin (a b : ℤ_[p]) : ∃ f : Multiplicative (ℤ_[p] × ℤ_[p]) →ₜ* Multiplicative ℤ_[p], ∀ z, f (.ofAdd z) = .ofAdd (a * z.1 + b * z.2) :=
    ⟨Aux.mulHom (.coprod (.mulLeft a) (.mulLeft b)) (by fun_prop : Continuous fun z : _ × _ => a * z.1 + b * z.2), fun _ => rfl⟩
  choose l hl using lin
  choose f f1 f2 f3 using fun k => onto.exists_char (fun i => (Q i).w) (fun i => .inl (mem i)) (fun i j g a e => d i j ⟨g, a, e⟩)
    fun i => (l (δ (.inl i) k) (δ (.inr i) k)).comp (c i)
  choose F hF using fun k => Aux.exists_cl (S := T.S ∪ A) (f k) fun w n => f3 k w (mt .inr n) fun i m => n (.inl (System.prime_subset T.level.stable (mem i) m))
  obtain ⟨E, hE⟩ := Aux.exists_pi F
  refine ⟨E, fun w hw g m l => hE _ 0 fun k => (hF k g l).trans (f2 k w (.inl (T.level.2 hw)) (fun i => ?_) _ m), fun i => ⟨hE _ _ fun k => ?_, hE _ _ fun k => ?_⟩⟩
  · exact (System.disjoint_prime (isLevel_pPlaces _).stable (deep i).moving.not_mem_pPlaces).notMem_of_mem_left hw
  · have m := (deep i).isTau.1
    rw [hF k _ m.2, f1 k i _ (Place.I_le_D _ m.1), ContinuousMonoidHom.comp_toFun, c1 i _ rfl, hl]; simp [δ]
  · have m := (deep i).isFrob
    rw [hF k _ m.1, f1 k i _ m.mem_D, ContinuousMonoidHom.comp_toFun, c2 i _ rfl, hl]; simp [δ]

def Moves (x : Pt X O) (v : Place p) : Prop := ∀ (L : Fld D) φ, v.IsFrob L.U φ → ∀ H, Cyclo H → IsUnit (H.eval₂ x.tw.coef (x.tw.ch φ))

theorem exists_level [IsLocalRing O] {x : Pt X O} {η} (h : At b L x η W) {Z} (hZ : IsPrimeSet D.K.toSubgroup Z) (mem : ∀ i, (W i).w ∈ Z) :
    ∃ T : KuriharaLevel D.K, x.T.S ∪ Z ⊆ T.S ∧ IsTame (T.res L.le_K) (fun i => (W i).mark L.U) ∧ ∀ v ∈ T.S \ x.T.S, v ∈ Z ∨ Moves x v := by
  obtain ⟨H, _, _, a, ⟨g, g1, g2⟩, un⟩ := exists_moving x.tw
  obtain ⟨n, n0, -, m⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := L.U.toSubgroup)) g.1
  let N := (a.comp (Cl.map (L := L.U.toSubgroup) L.le_K (subset_refl x.T.S)).toMonoidHom).ker
  have hN : ∀ {g}, g ∈ L.U.toSubgroup → (cl _ _ g ∈ N ↔ a (cl _ _ g) = 1) := fun m => (congrArg a (Cl.map_cl _ _ m)).congr_left
  let T : KuriharaLevel D.K := ⟨_, x.T.lv.level.union hZ⟩
  obtain ⟨A, hA, tame, mv⟩ := exists_tame (.of_subgroup (x.T.lv.res L.le_K).level N ⟨_, m, by simp [g1], (hN m).not.2 (by
    rwa [cl_pow' g.2, map_pow, pow_eq_one_iff_left n0.ne', cl_of_mem g.2])⟩) (T.res L.le_K) h.isDeep (fun i => .inr (mem i)) h.distinct
  refine ⟨⟨_, T.level.union (isPrimeSet_primesOf _ hA.finite)⟩, Set.subset_union_left,
    tame.mono fun w => Or.imp_right fun m => ⟨w, m, w.mem_prime_self _⟩, fun v hv => hv.1.imp (·.resolve_left hv.2) fun ⟨w, m, e⟩ L' φ hφ => ?_⟩
  obtain ⟨q, d, n, ⟨g, hg, eq⟩, ne⟩ := mv w m
  exact un φ (frob_ne a L L' (n ∘ .inl) d.isFrob ((hN d.isFrob.1).not.1 ne) ((prime_eq ⟨g, L.le_K hg, eq⟩).le e) hφ).2

theorem red_fin {T : KuriharaLevel L.U} (h : T.IsFin η) (g) (m : g ∈ L.U) : y.V.red (η g) = 1 := by
  obtain ⟨k, e⟩ := fin_pow h m
  exact iterateFrobenius_inj _ p k (by rw [iterateFrobenius_def, ← map_pow, e, map_one, map_one])

theorem ev_part {a : Finset ι → O} {u : ι → O} {e : κ → ι} (inj : Injective e) (h : ∀ J, ∀ i ∈ J, i ∉ Set.range e → a J * u i = 0) :
    G.ev (G.part e a) (u ∘ e) = G.ev a u := by
  refine Fintype.sum_of_injective _ (Finset.image_injective inj) _ _ (fun J n => ?_) fun J => by rw [Finset.prod_image inj.injOn]; rfl
  obtain ⟨i, m, n⟩ := Finset.not_subset.1 fun s : J ⊆ Finset.univ.image e => n ((Finset.subset_image_iff.1 s).imp fun _ => And.right)
  rw [← J.mul_prod_erase u m, ← mul_assoc, h J i m (by simpa using n), zero_mul]

theorem map_ev {O' : Type} [CommRing O'] (j : O →+* O') (a : Finset ι → O) (u) : j (G.ev a u) = G.ev (fun J => j (a J)) fun i => j (u i) := by simp [G.ev]

theorem eq_of_lead [IsDomain O] {P P' : MvPolynomial ι O} {f f' n n' c c'} (h : Lead n f (.C c * P)) (h' : Lead n' f' (.C c' * P')) (a : Associated f f')
    (c0 : c ≠ 0) (c0' : c' ≠ 0) (e : P.constantCoeff = 1) (e' : P'.constantCoeff = 1) : P' = P := by
  obtain ⟨u, rfl⟩ := a
  obtain ⟨r, hr, eq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 (u.isUnit.map PowerSeries.constantCoeff)
  replace h := h.mul (.zero u.1)
  rw [eq, mul_right_comm, ← map_mul] at h
  have le : ∀ {m n f c d} {P : MvPolynomial ι O}, Lead n f (.C c * P) → c ≠ 0 → P.constantCoeff = 1 → Lead m f d → m ≤ n := fun h c0 e ⟨g, k, _⟩ =>
    not_lt.1 fun lt => c0 (by simpa [e] using congrArg MvPolynomial.constantCoeff (h.coeff.symm.trans (PowerSeries.X_pow_dvd_iff.1 ⟨g, k⟩ _ lt)))
  obtain rfl := (le h' c0' e' h).antisymm (le h (mul_ne_zero c0 hr.ne_zero) e h')
  have k := h'.unique h
  obtain rfl : c' = c * r := by simpa [e, e'] using congrArg MvPolynomial.constantCoeff k
  exact mul_left_cancel₀ (MvPolynomial.C_ne_zero.2 c0') k

theorem lead_of_through {A : Type} [CommRing A] [IsDomain A] {θ : Sys D.B L.U X.Λ} {x : BoundaryTwist D.B L.U X.Λ A} {Q : ι → Marked p} (h : θ.Through x Q)
    (un : IsUnit (θ.val x)) (j : A →+* O) {F} {u : ι → O} {d : ι → A} (d0 : ∀ i, d i ≠ 0) (arc : (x.map j).IsArc F Q (fun i => j (d i) * u i) fun i => j (d i))
    (ne : ∀ v ∈ F.T.S \ (x.T.S ∪ ⋃ i, (Q i).w.prime L.U), ∀ φ, v.IsFrob L.U φ → x.iwasawaTwist (θ.base.euler x.T.S v φ) ≠ 0) :
    ∃ n, ∃ c ≠ 0, Lead n (θ.val F) (j c * G.ev (j ∘ θ.poly x Q) u) := by
  obtain ⟨g, g1, g2⟩ := (h.map j).val_arc arc
  have e0 : θ.eul x (F.T.S \ (x.T.S ∪ ⋃ i, (Q i).w.prime L.U)) ≠ 0 := nonZeroDivisors.ne_zero
    (θ.base.eul_mem ((nonZeroDivisors A).comap x.iwasawaTwist) fun v m φ f => mem_nonZeroDivisors_of_ne_zero (ne v m φ f))
  have c0 : ∏ i, θ.cof x (Q i) ≠ 0 := (IsUnit.prod_univ_iff.2 h.base.simple).ne_zero
  refine ⟨_, _, mul_ne_zero (mul_ne_zero e0 c0) (mul_ne_zero un.ne_zero (Finset.univ.prod_ne_zero_iff.2 fun i _ => d0 i)), g, g1, g2.trans ?_⟩
  rw [j.map_mul, mul_assoc (j _), h.kuriharaNumber_map, G.ev, Finset.mul_sum, j.map_mul, map_prod]
  refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
  rw [comp_apply, show θ.kurihara₂ x Q J = θ.val x * θ.poly x Q J from (Ring.mul_inverse_cancel_left _ _ un).symm]
  simp only [Expansion.mono, Finset.prod_mul_distrib, ← Finset.prod_mul_prod_compl J d, map_mul, map_prod, comp_apply]; ring

theorem lead (hM : M.Laws) (h : At b L y.x η W) (t) (un : IsUnit ((M.sys t b L).val (y.x.to L η))) (j : y.V.O →+* O) (F) (u : ι → O) (d : ι → y.V.O)
    (d0 : ∀ i, d i ≠ 0) (arc : ((y.x.to L η).map j).IsArc F (fun i => (W i).mark L.U) (fun i => j (d i) * u i) fun i => j (d i))
    (cov : ∀ v ∈ F.T.S \ y.x.T.S, (∃ i, v ∈ (W i).w.prime L.U) ∨ Moves y.x v) :
    ∃ n, ∃ c ≠ 0, Lead n ((M.sys t b L).val F) (j c * G.ev (j ∘ M.A t b L y.x η W) u) := by
  classical
  obtain ⟨κ, _, e, inj, he⟩ : ∃ (κ : Type) (_ : Fintype κ) (e : κ → ι), Injective e ∧ Set.range e = {i | η ((W i).mark L.U).φ = 1} :=
    ⟨_, Subtype.fintype _, _, Subtype.val_injective, Subtype.range_coe⟩
  have th := hM.through y.near (h.comp inj) t fun i => he.le ⟨i, rfl⟩
  rw [← ev_part inj fun J i m n => by rw [comp_apply, Meas.A, if_neg fun a => n (he.ge (a i m)), map_zero, zero_mul],
    show G.part e (j ∘ M.A t b L y.x η W) = _ from congrArg (j ∘ ·) ((hM.A_comp y.near h t inj).symm.trans (hM.A_eq y.near (h.comp inj) t fun i => he.le ⟨i, rfl⟩))]
  refine lead_of_through th un j (fun i => d0 (e i)) (arc_comp arc e) fun v ⟨m, n⟩ φ f => ?_
  obtain ⟨i, hi⟩ | mv := cov v ⟨m, n ∘ .inl⟩
  · rw [← th.norm.base.eul_prime (n ∘ .inl) f, prime_eq hi, th.norm.base.eul_prime ((W i).notMem y.x.T) (h.isDeep i).isFrob]
    refine (hM.associated_one_sub_euler y.near h t i).ne_zero_iff.1 (sub_ne_zero.2 fun eq => ?_)
    obtain ⟨a, rfl⟩ := he.ge eq.symm
    exact n (.inr (Set.mem_iUnion.2 ⟨a, hi⟩))
  · have := mv L φ f _ (hM.cyclo (fun m => n (.inl (y.x.T.ramifiedPlaces_subset_sliceModulus m))) t b L)
    rw [iw_euler_eq_eval, h.coef_to, h.ch_to_eq_mul f.1]
    apply IsUnit.ne_zero
    rw [y.V.isUnit_iff, Polynomial.hom_eval₂] at this ⊢
    rwa [map_mul, red_fin h.fin _ f.1, mul_one]

theorem exists_placeAboveAuxiliaryPrime_eq (z : PlaceAboveAuxiliaryPrime D) {v} (h : v ∈ z.w.prime L.U) : ∃ z' : PlaceAboveAuxiliaryPrime D, z'.1 = z.1 ∧ z'.w = v :=
  let ⟨g, m, e⟩ := h; ⟨(z.1, (⟨g, L.le_K m⟩ : D.GK) * z.2), rfl, (mul_smul g z.2.1 _).trans e⟩

theorem exists_full {x : Pt X O} {η} (h : At b L x η W) : ∃ (n : ℕ) (V : Fin n → PlaceAboveAuxiliaryPrime D) (Z : _), At b L x η (Sum.elim W V) ∧ IsPrimeSet D.K.toSubgroup Z ∧
    (∀ i, (Sum.elim W V i).w ∈ Z) ∧ ∀ v ∈ Z, ∃ i, v ∈ (Sum.elim W V i).w.prime L.U := by
  have ps : ∀ U, IsPrimeSet U (⋃ i, (W i).w.prime U) := fun U =>
    ⟨fun g hg w hw => Set.mem_iUnion.2 ((Set.mem_iUnion.1 hw).imp fun _ => (Place.isPrimeSet_prime U _).stable g hg w), by
      rw [Set.image_iUnion]; exact Set.finite_iUnion fun _ => (Place.isPrimeSet_prime U _).finite⟩
  obtain ⟨n, v, mem, ex, inj⟩ := (((ps D.K).mono (L := L.U.toSubgroup) L.le_K).diff (ps L.U).stable).exists_reps
  choose π hπ using fun a => Set.mem_iUnion.1 (mem a).1
  choose V V1 V2 using fun a => exists_placeAboveAuxiliaryPrime_eq (L := .K) _ (hπ a)
  obtain rfl : (fun a => (V a).w) = v := funext V2
  refine ⟨n, V, _, ⟨h.1, h.2, h.3, Sum.forall.2 ⟨h.4, fun a => by rw [Sum.elim_inr, V1, h.4]⟩, ?_⟩, ps _,
    Sum.forall.2 ⟨fun i => Set.mem_iUnion.2 ⟨i, Place.mem_prime_self ..⟩, fun a => (mem a).1⟩,
    fun v m => Sum.exists.2 (or_iff_not_imp_left.2 fun n => (ex v ⟨m, mt Set.mem_iUnion.1 n⟩))⟩
  rintro (i | i) (j | j) m
  · rw [h.5 i j m]
  · cases (mem j).2 (Set.mem_iUnion.2 ⟨i, m⟩)
  · cases (mem i).2 (Set.mem_iUnion.2 ⟨j, (prime_eq m).ge (Place.mem_prime_self ..)⟩)
  · obtain ⟨g, a, e⟩ := m; rw [inj i j g a e]

end ArtinSoluble.L.SliceTheory.SliceEulerFactors
