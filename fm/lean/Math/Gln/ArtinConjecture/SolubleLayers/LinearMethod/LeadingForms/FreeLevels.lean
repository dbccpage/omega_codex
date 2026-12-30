import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.BoundaryRings
noncomputable section
namespace ArtinSoluble.L.Lead
open Function Filter Groups Lines
open Fix (Lev)
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T U V : Lev K} {Z : Set (Place p)} {𝒢 : Groups K} {B : Base p}
  [B.Over K.toSubgroup] {A R ι : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [CommRing R]
  {H : Place p → Polynomial A} {Q : ι → Marked p}

variable (B K) in
def gen : Set (Place p) := {w | ∃ q : Marked p, q.IsDeep K ∧ w ∈ q.w.prime K ∧ B.ell q.φ ≠ 0}

variable (B S H) in
structure IsEul : Prop where
  odd : p ≠ 2
  complex : TotallyComplex K.toSubgroup
  smul : ∀ w ∉ S.S, ∀ g ∈ K.toSubgroup, H (g • w) = H w
  one : ∀ w ∈ gen K B \ S.S, (H w).coeff 0 = 1

theorem IsEul.mono (h : IsEul S B H) (k : S.S ⊆ T.S) : IsEul T B H :=
  ⟨h.1, h.2, fun w n => h.smul w (n <| k ·), fun w n => h.one w ⟨n.1, (n.2 <| k ·)⟩⟩

theorem IsEul.normRel (h : IsEul S B H) : (zero K H).NormRel S.S := ⟨S.level, h.smul, by simp⟩

theorem IsEul.eul_prime (h : IsEul S B H) {w : Place p} {φ} (hw : w ∉ S.S) (hφ : w.IsFrob K φ) :
    𝒢.eul B H S (w.prime K) = (H w).aeval (𝒢.u B A S φ) := by rw [eul, h.normRel.eul_prime hw hφ, ι_euler]

variable (B T U) in
structure Free : Prop where
  le : T.S ⊆ U.S
  gen : U.S \ T.S ⊆ gen K B
  onto : Aux.Onto K ℤ_[p] T.S (U.S \ T.S)

theorem eventually_inf {G : Type} [CommGroup G] {g : G} (n : ¬ IsOfFinOrder g) (h : G) : ∀ᶠ i : ℤ in cofinite, ¬ IsOfFinOrder (h * g ^ i) :=
  Set.Finite.eventually_cofinite_notMem (s := {i : ℤ | IsOfFinOrder (h * g ^ i)}) <| Set.Subsingleton.finite fun i a j b => by_contra fun ne => by
    obtain ⟨m, m0, e⟩ := isOfFinOrder_iff_zpow_eq_one.1 (IsOfFinOrder.mul a (IsOfFinOrder.inv b))
    rw [← div_eq_mul_inv, mul_div_mul_left_eq_div, div_eq_mul_inv, ← zpow_sub, ← zpow_mul] at e
    exact n (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, mul_ne_zero (sub_ne_zero.2 ne) m0, e⟩)

variable (𝒢 B T) in
theorem exists_unit : ∃ g : K.toSubgroup, eps p g = 1 ∧ 𝒢.pr T g ∈ (𝒢.edge B T).D ∧ B.ellRestrict K g ≠ 1 := by
  obtain ⟨c, hc⟩ : ∃ c, c ∉ B.LimitFieldOfE := by
    by_contra! h
    simpa [(Subgroup.eq_top_iff' B.LimitFieldOfE.toSubgroup).2 h] using B.index_EL_eq_two
  obtain ⟨x, i, ⟨a, b⟩, n⟩ := B.exists_ell_ne (K ⊓ K.comap (MulAut.conj c).toMonoidHom (IsTopologicalGroup.continuous_conj c)) (B.place_mem 1)
  have m (g) (y : K.toSubgroup) (h : y.1 ∈ (B.place g).I) : 𝒢.pr T y ∈ unitsIn (𝒢.pr T) (pPlaces p) :=
    Subgroup.mem_iSup_of_mem _ (Subgroup.mem_iSup_of_mem (B.place_mem g) ⟨y, h, rfl⟩)
  refine ⟨⟨x, a⟩ / ⟨c * x * c⁻¹, b⟩, by simp, ?_, ?_⟩ <;> rw [map_div]
  · exact div_mem (m 1 _ i) (m (1 * c⁻¹) _ (by rw [B.place_mul, Place.mem_I_smul]; simpa [mul_assoc] using i))
  · refine div_ne_one.2 fun e : B.ell x = B.ell (c * x * c⁻¹) => n ?_
    simpa [B.ell_conj, Base.sign, hc, CharZero.eq_neg_self_iff] using e

theorem eq_one_of_aeval {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsDomain R] (f : Iwasawa A G →+* R)
    (z : ∀ a ∈ IsLocalRing.maximalIdeal A, f (algebraMap _ _ a) = 0) (g : G) (P : Polynomial A) (u : IsUnit (P.coeff 0))
    (e : f (P.aeval (.of A g)) = 0) : f (.of A g) = 1 := by
  induction P using (Polynomial.degree_lt_wf (R := A)).induction with | _ P ih
  have r : P = .C (P.eval 1) + (.X - .C 1) * (P /ₘ (.X - .C 1)) := by
    rw [Polynomial.X_sub_C_mul_divByMonic_eq_sub_modByMonic, Polynomial.modByMonic_X_sub_C_eq_C_eval]; ring
  have lt : (P /ₘ (.X - .C 1)).degree < P.degree := Polynomial.degree_divByMonic_lt _ _ (fun h => by simp [h] at u)
    (by rw [Polynomial.degree_X_sub_C]; simp)
  generalize P /ₘ _ = P', P.eval 1 = a at r lt
  subst r
  have m : ¬ IsUnit a := fun h => (IsUnit.map f ((Iwasawa.isUnit_iff (p := p) _).2 (by simpa using h))).ne_zero e
  have : f (.of A g) = 1 ∨ f (P'.aeval (.of A g)) = 0 := by simpa [z a m, sub_eq_zero] using e
  rw [Polynomial.coeff_add, Polynomial.coeff_C_zero] at u
  exact this.elim id (ih _ lt (by simpa using (IsLocalRing.isUnit_or_isUnit_of_isUnit_add u).resolve_left m))

theorem IsEul.exists_free (h : IsEul T B H) {𝔞 : Ideal (𝒢.𝔸 B A T)} (ne : 𝔞 ≠ ⊤) : ∃ U, Free T U B ∧ 𝒢.eul B H T (U.S \ T.S) ∉ 𝔞 := by
  obtain ⟨k, _, x, le, z⟩ : ∃ (k : Type) (_ : Field k) (x : 𝒢.𝔸 B A T →+* k), 𝔞 ≤ RingHom.ker x ∧ (𝒢.edge B T).𝕀 A ≤ RingHom.ker x := by
    obtain ⟨𝔫, m, le⟩ := 𝔞.exists_le_maximal ne
    exact ⟨_, Ideal.Quotient.field 𝔫, Ideal.Quotient.mk 𝔫, le.trans Ideal.mk_ker.ge,
      ((IsAdicComplete.le_jacobson_bot _).trans (sInf_le ⟨bot_le, m⟩)).trans Ideal.mk_ker.ge⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : K.toSubgroup →* kˣ, ∀ g, χ g = x (algebraMap (Iwasawa A (𝒢.G T)) _ (.of A (𝒢.pr T g))) :=
    ⟨(Units.map x.toMonoidHom).comp (((𝒢.edge B T).univ A).comp (𝒢.pr T).toMonoidHom), fun _ => rfl⟩
  obtain ⟨g, g1, g2, g3⟩ := exists_unit T 𝒢 B
  have i1 : ¬ IsOfFinOrder (B.ellRestrict K g) := fun f => g3 f.eq_one'
  have i2 : ¬ IsOfFinOrder (χ g) := fun f => by
    obtain ⟨n, n0, e⟩ := f.exists_pow_eq_one
    refine (((𝒢.edge B T).isUnit_of_sub_mem (Λ := A) (pow_mem g2 n) (fun e => i1 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, ?_⟩))
      (x := .of A (𝒢.pr T g ^ n) - 1) (by simp)).map x).ne_zero ?_
    · rwa [map_pow, Base.edge_ℓ, Base.HasEll.ellOn_apply] at e
    · simp only [map_sub, map_one, map_pow, ← hχ, ← Units.val_pow_eq_pow_val, e, Units.val_one, sub_self]
  obtain ⟨Z, h1, h2, h3⟩ := Aux.exists_onto h.odd h.complex T.level
    (𝒜 := Subtype.val '' {a : K.toSubgroup | ¬ IsOfFinOrder (B.ellRestrict K a) ∧ ¬ IsOfFinOrder (χ a)}) <| .of_mul fun a ha => by
      have ev (a : K.toSubgroup) := (eventually_inf i1 (B.ellRestrict K a)).and (eventually_inf i2 (χ a))
      simp only [← map_zpow, ← map_mul] at ev
      obtain ⟨n, e, e'⟩ := ((ev 1).and (ev ⟨a, ha.1⟩)).exists
      exact ⟨g.1 ^ n, Subgroup.zpow_mem _ (by exact ⟨g.2, g1⟩) n, ⟨_, e, one_mul _⟩, _, e', rfl⟩
  have out (w) (m : w ∈ Z) : w ∉ T.S := by simpa only [one_smul] using h1.avoid _ m 1
  have e : (add T h1.primeSet).S \ T.S = Z := Set.union_diff_cancel_left fun w m => out w m.2 m.1
  have key (w) (m : w ∈ Z) : w ∈ gen K B ∧ ∀ φ, w.IsFrob K φ → IsUnit (x (𝒢.ι B A T ((zero K H).euler T.S w φ))) := by
    obtain ⟨q, q1, q2, q3, -, ⟨_, ⟨a, a1, rfl⟩, -, a3⟩, -⟩ := h1.frob w m
    have d : q.IsDeep K := ⟨q3, h2 _ q1⟩
    have c := cl_mul (S := T.S) a.2 (ramKer_le K _ a3)
    rw [mul_inv_cancel_left, cl_eq_one_of_mem_ramKer a3, mul_one] at c
    have l : B.ell q.φ ≠ 0 := fun z => by
      have := congrArg (B.ellOn (toCl K.toSubgroup T.S)) c
      rw [cl_of_mem d.isFrob.1, cl_coe, Base.HasEll.ellOn_apply, Base.HasEll.ellOn_apply, z] at this
      exact a1.1 ((show 1 = B.ellRestrict K a from this) ▸ .one)
    refine ⟨⟨q, d, q2, l⟩, fun φ hφ => Ne.isUnit fun r => a1.2 ?_⟩
    rw [h.normRel.euler_eq (out _ q1) d.isFrob q2 hφ, ι_euler, u, cls, c, ← cls, ← projection_eq_class, Polynomial.aeval_algebraMap_apply] at r
    rw [show χ a = 1 from Units.ext ((hχ a).trans (eq_one_of_aeval (p := p) (x.comp (algebraMap (Iwasawa A (𝒢.G T)) _))
      (fun b m => z (Ideal.mem_map_of_mem _ (Edge.algebraMap_mem_I _ m))) _ (H q.w)
      (by rw [h.one _ ⟨⟨q, d, Place.mem_prime_self _ _, l⟩, out _ q1⟩]; exact isUnit_one) r))]
    exact .one
  refine ⟨add T h1.primeSet, ⟨Set.subset_union_left, ?_, ?_⟩, ?_⟩ <;> rw [e]
  exacts [fun w m => (key w m).1, h3, fun m => ((zero K H).isUnit_eul (x.comp (𝒢.ι B A T).toRingHom) fun w m => (key w m).2).ne_zero (le m)]

theorem IsEul.eq_top (h : IsEul S B H) (k : S.S ⊆ T.S) (x : 𝒢.𝔸 B A S →+* R) (𝔞 : Ideal R)
    (m : ∀ U, Free T U B → x (𝒢.eul B H S (U.S \ T.S)) ∈ 𝔞) : 𝔞 = ⊤ := by_contra fun n => by
  obtain ⟨U, f, e⟩ := (h.mono k).exists_free (Ideal.comap_ne_top (x.comp (𝒢.lower B A k)) n)
  exact e (by simpa only [Ideal.mem_comap, RingHom.comp_apply, lower_eul k (ps U T)] using m U f)

theorem IsEul.ind (h : IsEul S B H) (k : S.S ⊆ T.S) (x : 𝒢.𝔸 B A S →+* R) (P : R → Prop) (z : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (mul : ∀ a b, P b → P (a * b)) (m : ∀ U, Free T U B → P (x (𝒢.eul B H S (U.S \ T.S)))) : P 1 :=
  (Ideal.eq_top_iff_one _).1 (h.eq_top k x ⟨⟨⟨{a | P a}, add _ _⟩, z⟩, mul⟩ m)

theorem IsEul.cancel (h : IsEul S B H) (k : S.S ⊆ T.S) (x : 𝒢.𝔸 B A S →+* R) (n : ℕ) {a b : R}
    (m : ∀ U, Free T U B → x (𝒢.eul B H S (U.S \ T.S)) ^ n * a = x (𝒢.eul B H S (U.S \ T.S)) ^ n * b) : a = b := by
  have := Ideal.radical_eq_top.1 (h.eq_top k x (Ideal.radical ((LinearMap.mulRight R a).eqLocus (.mulRight R b))) fun U f => ⟨n, m U f⟩)
  simpa using (Ideal.eq_top_iff_one _).1 this

variable (𝒢) in
theorem exists_coord (h : Aux.Onto K ℤ_[p] T.S Z) (hV : Z ⊆ V.S) (n : IsNew K S.S Q) (hT : ∀ i, (Q i).w ∈ T.S) (k : ι ⊕ ι)
    (m : ∀ i, k = .inl i → (Q i).w ∈ V.S) : ∃ a : 𝒢.G V →ₜ* Multiplicative ℤ_[p],
      a (𝒢.cls V (k.elim (Q · |>.τ) (Q · |>.φ))) = .ofAdd 1 ∧ (∀ j ≠ k, a (𝒢.cls V (j.elim (Q · |>.τ) (Q · |>.φ))) = 1) ∧
      ∀ w ∈ pPlaces p, ∀ g : K.toSubgroup, g.1 ∈ w.D → a (𝒢.pr V g) = 1 := by
  have mem (j : ι ⊕ ι) : j.elim (Q · |>.τ) (Q · |>.φ) ∈ (Q (j.elim id id)).w.D ⊓ K := by
    rcases j with i | i
    exacts [⟨Place.I_le_D _ (n.deep i).isTau.1.1, (n.deep i).isTau.1.2⟩, ⟨(n.deep i).isFrob.mem_D, (n.deep i).isFrob.mem⟩]
  obtain ⟨f, f1, f2, f3⟩ : ∃ f : ↥((Q (k.elim id id)).w.D ⊓ K) →ₜ* Multiplicative ℤ_[p], f ⟨_, mem k⟩ = .ofAdd 1 ∧
      (∀ x, x.1 = k.swap.elim (Q · |>.τ) (Q · |>.φ) → f x = 1) ∧ ((Q (k.elim id id)).w ∉ V.S → ∀ x, x.1 ∈ (Q (k.elim id id)).w.I → f x = 1) := by
    rcases k with i | i
    · obtain ⟨f, a, b, -⟩ := (n.deep i).exists_coords
      exact ⟨(ContinuousMonoidHom.fst (Multiplicative ℤ_[p]) (Multiplicative ℤ_[p])).comp f, congrArg Prod.fst (a _ rfl),
        fun x e => congrArg Prod.fst (b x e), (absurd (m i rfl) ·)⟩
    · obtain ⟨f, a, b⟩ := (Q i).w.exists_unramChar K
      exact ⟨f, b _ (n.deep i).isFrob, fun x e => a x (e ▸ (n.deep i).isTau.1.1), fun _ => a⟩
  obtain ⟨F, F1, F2, F3⟩ := h.exists_char (fun _ : Unit => (Q (k.elim id id)).w) (fun _ => hT _) (fun _ _ _ _ _ => rfl) fun _ => f
  obtain ⟨E, hE⟩ := Aux.exists_cl (S := V.S) F fun w hw => by
    by_cases hi : w ∈ (Q (k.elim id id)).w.prime K
    · exact Aux.unram_of_mem_prime F hi fun x hx => (F1 () x (Place.I_le_D _ hx)).trans (f3 (hw <| System.prime_subset V.level.stable · hi) _ hx)
    · exact F3 w (hw <| hV ·) fun _ => hi
  obtain ⟨a, ha⟩ := @Groups.lift _ _ 𝒢 V (Multiplicative ℤ_[p]) _ _ (inferInstanceAs (T1Space ℤ_[p])) (fun _ => inferInstance) E
  refine ⟨a, ?_, fun j ne => ?_, fun w hw g hg => ?_⟩
  · rw [ha, hE _ (mem k).2, F1 () _ (mem k).1]; exact f1
  · rw [ha, hE _ (mem j).2]
    by_cases e : k.elim id id = j.elim id id
    · obtain rfl : j = k.swap := by clear * - e ne; cases j <;> cases k <;> simp_all
      exact (F1 () _ (by rw [e]; exact (mem _).1)).trans (f2 _ rfl)
    · exact F2 _ (hT _) (fun _ ⟨g, hg, r⟩ => e (n.inj _ _ g hg r)) _ (mem j).1
  · rw [projection_eq_class, ha, hE _ g.2]
    exact F2 w (T.level.pPlaces_subset hw) (fun _ => (System.disjoint_prime S.level.stable (n.not_mem _)).notMem_of_mem_left (S.level.pPlaces_subset hw)) g hg

open PowerSeries in
structure IsArc (Q : ι → Marked p) (x : 𝒢.𝔸 B A S →+* R) (h : S.S ⊆ V.S) (F : 𝒢.𝔸 B A V →+* PowerSeries R) (a b : ι → R) : Prop where
  const : ∀ r, constantCoeff (F r) = x (𝒢.lower B A h r)
  alg : ∀ c : A, F (algebraMap _ _ c) = PowerSeries.C (x (algebraMap _ _ c))
  tau : ∀ i, F (𝒢.u B A V (Q i).τ) = 1 + PowerSeries.C (a i) * X
  phi : ∀ i, F (𝒢.u B A V (Q i).φ) = 1 - PowerSeries.C (b i) * X

open PowerSeries in
theorem exists_arc [Finite ι] (h : Aux.Onto K ℤ_[p] T.S Z) (hV : Z ⊆ V.S) (n : IsNew K S.S Q) (hT : ∀ i, (Q i).w ∈ T.S) (k : S.S ⊆ V.S)
    {x : 𝒢.𝔸 B A S →+* R} (one : ∀ i, x (𝒢.u B A S (Q i).φ) = 1) (a b : ι → R) (z : ∀ i, (Q i).w ∉ V.S → a i = 0) : ∃ F, IsArc Q x k F a b := by
  let σ := {k : ι ⊕ ι // ∀ i, k = .inl i → (Q i).w ∈ V.S}
  have free : IsFreeFamily p fun k : σ => 𝒢.cls V (k.1.elim (Q · |>.τ) (Q · |>.φ)) := fun k =>
    (exists_coord 𝒢 h hV n hT k.1 k.2).imp fun _ e => ⟨e.1, fun j ne => e.2.1 _ (ne ∘ Subtype.ext)⟩
  obtain ⟨F, F1, F2, F3⟩ : ∃ F : 𝒢.𝔸 B A V →+* PowerSeries R, (∀ r, constantCoeff (F r) = x (𝒢.lower B A k r)) ∧
      (∀ c : A, F (algebraMap _ _ c) = PowerSeries.C (x (𝒢.lower B A k (algebraMap _ _ c)))) ∧ ∀ j : σ, F (𝒢.u B A V (j.1.elim (Q · |>.τ) (Q · |>.φ))) =
        PowerSeries.C (x (𝒢.lower B A k (𝒢.u B A V (j.1.elim (Q · |>.τ) (Q · |>.φ))))) * (1 + PowerSeries.C (j.1.elim a (-b)) * X) :=
    exists_deformation free (x.comp (𝒢.lower B A k)) (fun j => (PowerSeries.C (j.1.elim a (-b)) * X : PowerSeries R))
      fun j => (by simp : constantCoeff (PowerSeries.C (j.1.elim a (-b)) * X) = 0)
  refine ⟨F, F1, by simpa using F2, fun i => ?_, fun i => by simpa [one, sub_eq_add_neg] using F3 ⟨.inr i, by simp⟩⟩
  by_cases m : (Q i).w ∈ V.S
  · simpa [u_tau (n.deep i) (n.not_mem i)] using F3 ⟨.inl i, by simpa⟩
  · simp [u_tau (n.deep i) m, z i m]

end ArtinSoluble.L.Lead
