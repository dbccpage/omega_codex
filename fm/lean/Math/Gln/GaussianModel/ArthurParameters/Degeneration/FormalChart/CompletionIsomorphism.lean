import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.ThickeningEmbedding
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong
import Gln.GaussianModel.Ramanujan.Variety.Smooth.LaurentChart
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.FrobeniusPowers

noncomputable section
namespace ArthurParameters.Cut.Chart
open RamanujanBound Variety Function Jet IsLocalRing Order

section
variable {R S : Type} [CommRing R] [CommRing S]

theorem coheight_split (I : Ideal R) (z : R) : coheight I = coheight (I.colon {z}) + coheight (I ⊔ .span {z}) := by
  let f := I.mkQ ∘ₗ LinearMap.toSpanSingleton R R z
  have a : f.ker = I.colon {z} := by ext; simp [f, -Submodule.mkQ_apply, LinearMap.ker_comp]
  have b : f.range = Submodule.map I.mkQ (Ideal.span {z}) := by rw [LinearMap.range_comp, LinearMap.range_toSpanSingleton]
  simp only [← Module.length_quotient]
  rw [← a, f.quotKerEquivRange.length_eq, ← (Submodule.quotientQuotientEquivQuotientSup I _).length_eq, ← b]
  exact Module.length_eq_add_of_exact _ _ f.range.injective_subtype f.range.mkQ_surjective (LinearMap.exact_subtype_mkQ _)

theorem mem_of_length [IsNoetherianRing R] (φ : R →+* S) (Q : Ideal R) (fin : coheight Q ≠ ⊤) (le : coheight Q ≤ coheight (Q.map φ))
    (prime : ∀ P : Ideal R, P.IsPrime → Q ≤ P → coheight (P.map φ) ≤ 1) {I : Ideal R} {z : R} (h : φ z ∈ I.map φ) : z ∈ Q ⊔ I := by
  have split (I : Ideal R) (z : R) : coheight (I.map φ) = coheight ((I.map φ).colon {φ z}) + coheight ((I ⊔ .span {z}).map φ) := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, ← coheight_split]
  have colon (I : Ideal R) (z : R) : coheight ((I.map φ).colon {φ z}) ≤ coheight ((I.colon {z}).map φ) :=
    coheight_anti (Ideal.map_le_iff_le_comap.2 fun a h => by simpa using Ideal.mem_map_of_mem φ (Submodule.mem_colon_singleton.1 h))
  have upper (I : Ideal R) : Q ≤ I → coheight (I.map φ) ≤ coheight I := by
    induction I using WellFoundedGT.induction with | _ I ih => ?_
    intro l
    by_cases t : I = ⊤; · simp [t, Ideal.map_top]
    by_cases p : I.IsPrime; · exact (prime I p l).trans (Order.one_le_iff_pos.2 (coheight_pos_of_lt_top (Ne.lt_top t)))
    obtain ⟨a, na, z, nz, m⟩ := (Ideal.not_isPrime_iff.1 p).resolve_left t
    rw [split I z, coheight_split I z]
    exact add_le_add ((colon I z).trans (ih _ (Ideal.le_colon.lt_of_not_ge fun h => na (h (by simpa))) (l.trans Ideal.le_colon)))
      (ih _ (by simpa) (le_sup_of_le_left l))
  have step (I : Ideal R) (z : R) (l : Q ≤ I) (e : coheight I ≤ coheight (I.map φ)) :
      coheight (I.colon {z}) ≤ coheight ((I.map φ).colon {φ z}) ∧ coheight (I ⊔ .span {z}) ≤ coheight ((I ⊔ .span {z}).map φ) := by
    have f := ne_top_of_le_ne_top fin (coheight_anti l)
    rw [coheight_split I z] at f e
    rw [split I z] at e
    exact ⟨(ENat.add_le_add_iff_right (ne_top_of_le_ne_top f le_add_self)).1 (e.trans (add_le_add le_rfl (upper _ (le_sup_of_le_left l)))),
      (ENat.add_le_add_iff_left (ne_top_of_le_ne_top f le_self_add)).1 (e.trans (add_le_add ((colon I z).trans (upper _ (l.trans Ideal.le_colon))) le_rfl))⟩
  have : coheight (Q ⊔ I) ≤ coheight ((Q ⊔ I).map φ) :=
    Submodule.fg_sup_span_induction (motive := fun I _ => coheight (Q ⊔ I) ≤ coheight ((Q ⊔ I).map φ)) (by simpa)
      (fun I z _ ih => sup_assoc Q I _ ▸ (step _ z le_sup_left ih).2) I (IsNoetherian.noetherian I)
  have := (step _ z le_sup_left this).1
  rw [show ((Q ⊔ I).map φ).colon {φ z} = ⊤ by simpa using Ideal.map_mono le_sup_right h] at this
  simpa using this

theorem coheight_map_le (P Q : Ideal R) [h : P.IsMaximal] : coheight (P.map (Ideal.Quotient.mk Q)) ≤ 1 := by
  refine (coheight_le_coheight_apply_of_strictMono _ (Ideal.orderEmbeddingOfSurjective _ (Ideal.Quotient.mk_surjective (I := Q))).strictMono _).trans ?_
  refine (coheight_anti (Ideal.le_comap_map (f := Ideal.Quotient.mk Q))).trans ?_
  rw [← Module.length_quotient, Module.length_eq_one_iff.2 (isSimpleModule_iff_isCoatom.2 h.1)]

variable (p : ℕ) [Fact p.Prime] [CharDvd R p] [CharDvd S p]

theorem map_frob (φ : R →+* S) (I : Ideal R) (e : ℕ) : (I.map (frob R p e)).map φ = (I.map φ).map (frob S p e) := by
  rw [Ideal.map_map, Ideal.map_map]; congr 1; ext; simp
end

variable {k : Type} [Field k] {X : Variety k} [X.Projective] [X.Integral] {T : Cone k} (p : ℕ) [Fact p.Prime]

theorem coheight_frob (x : X.Point) [CharDvd x.Ring p] (m : IsMax x) (s : Algebra.IsSmoothAt k x.ideal) (e : ℕ) :
    coheight ((maximalIdeal x.Ring).map (frob _ p e)) = ((p ^ e) ^ X.dim : ℕ) := by
  have : IsRegularLocalRing x.Ring := RegularLocal.of_formallySmooth k
  rw [← Module.length_quotient]
  exact RegularLocal.length_frob _ p e (by rw [IsLocalization.AtPrime.ringKrullDim_eq_height x.ideal, x.height_eq, Point.dim_eq_zero.2 m]; rfl)

variable [CharP k p] [IsAlgClosed k] [IsDomain X.A] (ψ : Chart X T)
include p

omit p [CharP k p] [Fact p.Prime] [IsAlgClosed k] [IsDomain X.A] [X.Projective] [X.Integral] in
theorem mem_of_ratio {n : ℕ} {g : X.G} {a : X.A} {F : T.Formal} {u v : T.B.A} (ha : a ∈ X.deg g)
    (q : tr T.core (n + 1) F * of T.core _ u = tr T.core _ (ψ.hom a) * of T.core _ v) {z : T.B.Point} (hz : z ∈ T.B.zeros T.core) (mu : u ∈ z.ideal) (nv : v ∉ z.ideal) :
    a ∈ (ψ.pt z).ideal := by
  rw [← tr_algebraMap, ← tr_algebraMap, ← map_mul, ← map_mul] at q
  have := Cone.value_congr hz q
  rw [map_mul, map_mul, Cone.value_algebraMap, Cone.value_algebraMap, Ideal.algebraMap_residueField_eq_zero.2 mu] at this
  simpa [nv, ψ.mem_pt_iff hz ha] using this

set_option maxHeartbeats 800000 in
theorem near_of_local {y : T.B.Point} (hy : y ∈ T.B.zeros T.core) (max : IsMax y) (smooth : ∀ x ∈ ψ.core, Algebra.IsSmoothAt k x.ideal) (K : Ideal X.A) [X.Homog K] (n : ℕ)
    {g : X.G} {a : X.A} (ha : a ∈ X.deg g) (mem : ∀ (N : ℕ) (Λ : Type) [CommRing Λ] (i : Jet T.core (n + N + 1) →+* Λ), (∀ {s}, s ∉ y.ideal → IsUnit (i (of T.core _ s))) →
      (∀ b : X.Form, b.val ∉ (ψ.pt y).ideal → IsUnit (i (ψ.jet _ b.val))) → i (ψ.jet _ a) ∈ K.map (i.comp (ψ.jet _))) : a ∈ (ψ.pt y).near K := by
  obtain ⟨x, hx⟩ : ∃ x, ψ.pt y = x := ⟨_, rfl⟩
  let J : Ideal x.Local := (K.map (algebraMap _ x.Ring)).comap (algebraMap _ x.Ring)
  have frac {b : X.Form} {a} (nb : b.val ∉ x.ideal) (ha : a ∈ X.deg b.deg) : x.frac b a ∈ J ↔ algebraMap _ x.Ring a ∈ K.map (algebraMap _ x.Ring) := by
    rw [← x.frac_spec nb ha]; exact (Ideal.mul_unit_mem_iff_mem (K.map _) (x.isUnit_ring_iff.2 nb)).symm
  obtain ⟨l, ⟨c, hc, nc⟩, b, hb, nb⟩ := x.exists_add_mem_cone g
  have hac := X.mul_mem ha hc rfl
  suffices x.frac ⟨_, b, hb⟩ (a * c) ∈ J by
    refine hx ▸ near_of_mem ha ((Ideal.mul_unit_mem_iff_mem _ (x.isUnit_ring_iff.2 nc)).1 ?_)
    rwa [← map_mul, ← frac (b := ⟨_, b, hb⟩) nb hac]
  suffices ∀ e : ℕ, x.frac ⟨_, b, hb⟩ (a * c) ∈ maximalIdeal x.Local ^ e ⊔ J by
    refine (Submodule.Quotient.mk_eq_zero J).1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal x.Local).ne_top).le ((Submodule.mem_iInf _).2 fun e => ?_))
    exact (Ideal.smul_top_eq_map (S := x.Local ⧸ J) _).ge (Ideal.mem_quotient_iff_mem_sup.2 (this e))
  intro e
  have char (R : Type) [CommRing R] [Algebra k R] : CharDvd R p := .map p (algebraMap k R)
  let Q := (maximalIdeal y.Ring).map (frob _ p e)
  let β := (Ideal.Quotient.mk Q).comp (algebraMap T.B.A y.Ring)
  have unit {s} (h : s ∉ y.ideal) : IsUnit (β s) := (y.isUnit_ring_iff.2 h).map (Ideal.Quotient.mk Q)
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := T.core) (J := RingHom.ker β) (fun a h => ⟨p ^ e, Ideal.Quotient.eq_zero_iff_mem.2 (by
    rw [map_pow]; exact Ideal.mem_map_of_mem (frob _ p e) fun u => y.isUnit_ring_iff.1 u (hy h))⟩) (IsNoetherian.noetherian _)
  obtain ⟨i, hi⟩ := exists_eval (I := T.core) (n := n + N + 1) β y (fun _ => unit) fun a h => hN (Ideal.pow_le_pow_right (by omega) h)
  have eq {s m u} (h : of T.core _ s * u = of T.core _ m) : β s * i u = β m := by rw [← hi, ← hi, ← h, map_mul]
  have unit' (b : X.Form) (h : b.val ∉ x.ideal) : IsUnit (i (ψ.jet _ b.val)) :=
    let ⟨_, hs, _, _, q, r⟩ := ψ.exists_frac b.mem (n + N + 1) y; isUnit_of_mul_isUnit_right (eq q ▸ unit (mt (r y hy hs).2 (hx ▸ h)))
  obtain ⟨φ, hφ⟩ := exists_local x (i.comp (ψ.jet _)) unit'
  have lift {γ u v} (hu : u ∈ T.B.deg γ) (hv : v ∈ T.B.deg γ) (nv : v ∉ y.ideal) (I : Ideal x.Local)
      (H : ∀ b : X.Form, b.val ∉ x.ideal → ∀ a ∈ X.deg b.deg, (∀ z ∈ T.B.zeros T.core, u ∈ z.ideal → v ∉ z.ideal → a ∈ (ψ.pt z).ideal) → x.frac b a ∈ I) : β u ∈ I.map φ := by
    obtain ⟨b, nb, a, ha, q⟩ := hx ▸ ψ.exists_ratio hy max (n + N + 1) hu hv nv
    refine (Ideal.unit_mul_mem_iff_mem _ (unit' b nb)).1 ?_
    rw [← hi, ← map_mul, show ψ.jet _ b.val * _ = _ from q, map_mul, ← show _ = i (tr T.core _ (ψ.hom a)) from hφ nb ha, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (H b nb a ha fun _ => ψ.mem_of_ratio ha q))
  have top : (maximalIdeal x.Local).map φ = (maximalIdeal y.Ring).map (Ideal.Quotient.mk Q) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun z h => ?_) (Ideal.map_le_iff_le_comap.2 (le_of_forms fun u mu => ?_))
    · obtain ⟨b, nb, a, ha, rfl⟩ := x.exists_frac z
      obtain ⟨s, hs, m, -, q, r⟩ := ψ.exists_frac ha (n + N + 1) y
      exact (Ideal.mul_unit_mem_iff_mem (y.ideal.map β) (unit' b nb)).1 ((Ideal.unit_mul_mem_iff_mem _ (unit hs)).1 (Set.mem_of_eq_of_mem
        ((congrArg _ (hφ nb ha)).trans (eq q)) (Ideal.mem_map_of_mem β ((r y hy hs).1 (hx ▸ not_not.1 (mt (x.isUnit_frac nb ha).2 h))))))
    · obtain ⟨_, ⟨c, hc, nc⟩, v, hv, nv⟩ := y.exists_add_mem_cone u.deg
      exact (Ideal.mul_unit_mem_iff_mem (Ideal.map φ _) (unit nc)).1 (map_mul β _ _ ▸ lift (T.B.mul_mem u.mem hc rfl) hv nv _
        fun b nb a ha H h => (x.isUnit_frac nb ha).1 h (hx ▸ H y hy (y.ideal.mul_mem_right _ mu) nv))
  have len : coheight ((maximalIdeal x.Local).map (frob _ p e)) ≤ ((p ^ e) ^ T.B.dim : ℕ) := by
    rw [← ψ.dim_eq, ← coheight_frob p x (hx ▸ ψ.isMax_pt hy max) (smooth x ⟨y, hy, hx⟩), ← x.map_maximalIdeal_local, ← map_frob]
    exact coheight_le_coheight_apply_of_strictMono _ (Monotone.strictMono_of_injective (fun _ _ => Ideal.map_mono) Ideal.map_injective_of_faithfullyFlat) _
  refine sup_le_sup_right (α := Ideal x.Local) (Ideal.map_le_iff_le_comap.2 fun z h => ?_) _
    (mem_of_length φ _ (ne_top_of_le_ne_top (ENat.natCast_ne_top _) len) (len.trans ?_) (fun P h l => ?_) ?_)
  · exact Ideal.pow_le_pow_right (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le (Ideal.pow_mem_pow h _)
  · rw [map_frob, top, ← map_frob, Ideal.map_quotient_self, ← coheight_frob p y max (T.smooth y (by simp)), ← Module.length_quotient, ← Module.length_eq_coheight]
    exact (Module.length_eq_of_surjective Ideal.Quotient.mk_surjective).le
  · refine (coheight_anti (Ideal.map_mono (show maximalIdeal _ ≤ P from fun z m => h.mem_of_pow_mem _ (l (Ideal.mem_map_of_mem (frob _ p e) m))))).trans ?_
    rw [top]
    exact coheight_map_le _ _
  · refine (Ideal.mul_unit_mem_iff_mem _ (unit' ⟨_, b, hb⟩ nb)).1 (Set.mem_of_eq_of_mem ((hφ (b := ⟨_, b, hb⟩) nb hac).trans (map_mul ..)) (Ideal.mul_mem_right _ (J.map φ) ?_))
    refine Ideal.map_le_iff_le_comap.2 (le_of_forms fun u mu => ?_) (mem N _ i (fun h => hi _ ▸ unit h) (hx ▸ unit'))
    obtain ⟨_, ⟨c, hc, nc⟩, v, hv, nv⟩ := x.exists_add_mem_cone u.deg
    have m := X.mul_mem u.mem hc rfl
    exact (Ideal.mul_unit_mem_iff_mem (J.map φ) (unit' ⟨_, c, hc⟩ nc)).1 (Set.mem_of_eq_of_mem ((hφ (b := ⟨_, v, hv⟩) nv m).trans (map_mul ..)).symm
      (Ideal.mul_mem_right _ (J.map φ) (Ideal.mem_map_of_mem φ ((frac (b := ⟨_, v, hv⟩) nv m).2 (Ideal.mem_map_of_mem _ (K.mul_mem_right c mu))))))

theorem near_of_jet (smooth : ∀ x ∈ ψ.core, Algebra.IsSmoothAt k x.ideal) {n : ℕ} {g : X.G} {a : X.A} (ha : a ∈ X.deg g) (z : tr T.core n (ψ.hom a) = 0)
    {x : X.Point} (hx : x ∈ ψ.core) : a ∈ x.near (X.vanishing ψ.core ^ n) := by
  obtain ⟨y, hy, max, le⟩ := ψ.exists_isMax hx
  refine Exists.imp (fun _ => And.imp_left (mt (@le _))) (ψ.near_of_local p hy max smooth (X.vanishing ψ.core ^ n) n ha fun N Λ _ i unit unit' => ?_)
  have core : T.core.map (i.comp (of T.core _)) ≤ (X.vanishing ψ.core).map (i.comp (ψ.jet _)) := Ideal.map_le_iff_le_comap.2 <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun l => by
    obtain ⟨b, nb, a, ha, q⟩ := ψ.exists_ratio hy max (n + N + 1) (T.part_le _ (T.π_part l)) T.unitForm.mem (Cone.unitForm_notMem hy)
    refine (Ideal.unit_mul_mem_iff_mem (Ideal.map _ _) (unit' b nb)).1 ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
    exact Set.mem_of_eq_of_mem ((congrArg i q).trans (map_mul ..)) (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (i.comp (ψ.jet _))
      (mem_vanishing.2 (Set.forall_mem_image.2 fun z hz => ψ.mem_of_ratio ha q hz (Cone.mem_core.1 hz l) (Cone.unitForm_notMem hz)))))
  obtain ⟨s, hs, m, q⟩ := exists_frac' (ψ.hom a) (n + N + 1) y
  obtain ⟨t, ht, r⟩ := (of_eq_zero (I := T.core) (n := n) (a := m)).1 (by simp [← approx_iff.1 (q.mono (n' := n) (by omega)), z]) y
  have := Ideal.pow_right_mono core n (Ideal.map_pow (i.comp (of T.core _)) _ n ▸ Ideal.mem_map_of_mem _ r)
  rwa [RingHom.comp_apply, smul_eq_mul, map_mul, ← approx_iff.1 q, map_mul, map_mul, Ideal.unit_mul_mem_iff_mem _ (unit ht), Ideal.unit_mul_mem_iff_mem _ (unit hs), ← Ideal.map_pow] at this

end ArthurParameters.Cut.Chart
