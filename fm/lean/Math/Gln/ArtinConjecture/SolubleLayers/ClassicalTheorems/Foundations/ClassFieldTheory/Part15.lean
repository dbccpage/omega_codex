import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part14
namespace ComplementsTheory
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace IdelicGaloisModules
section
variable {k : Fld} [NumberField k]
lemma ker_mem {Z : Subgroup (IdeleGroup₂ k)} (hZ : IsOpen (Z : Set (IdeleGroup₂ k))) {a : IdeleGroup₂ k} (ha : globalArtinMap k a = 1) :
    ∃ u, ∃ z ∈ Z, a = principalIdele₃ k u * z := by
  have hc := IdelicClassFields.classFieldTheoryStatements_holds
  have ho : IsOpen ((Z ⊔ (principalIdele₃ k).range : Subgroup (IdeleGroup₂ k)) : Set (IdeleGroup₂ k)) :=
    Subgroup.isOpen_mono le_sup_left hZ
  have hf : (Z ⊔ (principalIdele₃ k).range).FiniteIndex := (IdelicClassFields.openSub _ _ ho).2.2.1 le_sup_right
  obtain ⟨L, hL, e⟩ := hc.ge k _ ho hf le_sup_right
  obtain ⟨u, b, hb, h⟩ := (((hc.gr k).2.2 L hL).1 a 1 (by rw [ha]; rfl)).1 (one_mem _)
  obtain ⟨z, hz, _, ⟨w, rfl⟩, e2⟩ := Subgroup.mem_sup.1 ((e a).2 ⟨u, b, hb, h⟩)
  exact ⟨w, z, hz, by rw [← e2, mul_comm]⟩
def fp : IdeleGroup₂ k →* IdeleGroup₂ k := (MonoidHom.inr _ _).comp (MonoidHom.snd _ _)
lemma fp_apply (a : IdeleGroup₂ k) : fp a = (1, a.2) := rfl
lemma fp_fp (a : IdeleGroup₂ k) : fp (fp a) = fp a := rfl
lemma fp_of {a : IdeleGroup₂ k} (h : a.1 = 1) : fp a = a := Prod.ext h.symm rfl
def ContainsInfiniteIdeles (Z : Subgroup (IdeleGroup₂ k)) : Prop := ∀ x, ((x, 1) : IdeleGroup₂ k) ∈ Z
lemma fp_mul_inf (a : IdeleGroup₂ k) : a = (a.1, 1) * fp a := Prod.ext (by simp [fp_apply]) (by simp [fp_apply])
lemma fp_mem {Z : Subgroup (IdeleGroup₂ k)} (h : ContainsInfiniteIdeles Z) {a : IdeleGroup₂ k} : fp a ∈ Z ↔ a ∈ Z := by
  constructor
  · intro e
    rw [fp_mul_inf a]
    exact Z.mul_mem (h _) e
  · intro e
    have : fp a = ((a.1, 1) : IdeleGroup₂ k)⁻¹ * a := by
      rw [eq_inv_mul_iff_mul_eq, ← fp_mul_inf]
    rw [this]
    exact Z.mul_mem (Z.inv_mem (h _)) e
lemma containsInfiniteIdeles_unitIdeles (S : Set (HeightOneSpectrum (𝓞 k))) : ContainsInfiniteIdeles (UnitIdelesOutside S) := fun x => mem_unitIdelesOutside_iff.2 fun v _ => by
  rw [show evI v ((x, 1) : IdeleGroup₂ k) = 1 from rfl]; simp
lemma containsInfiniteIdeles_comap (v : HeightOneSpectrum (𝓞 k)) (V : Subgroup (AdicCompletionAt v)ˣ) : ContainsInfiniteIdeles (V.comap (evI v)) := fun x => by
  rw [Subgroup.mem_comap, show evI v ((x, 1) : IdeleGroup₂ k) = 1 from rfl]; exact one_mem _
lemma open_comap {v : HeightOneSpectrum (𝓞 k)} {V : Subgroup (AdicCompletionAt v)ˣ} (h : IsOpen (V : Set (AdicCompletionAt v)ˣ)) :
    IsOpen (V.comap (evI v) : Set (IdeleGroup₂ k)) := h.preimage (continuous_ideleComponent₂ v)
lemma valued_finiteComponent_principalIdele (v : HeightOneSpectrum (𝓞 k)) (u : kˣ) :
    Valued.v (evI v (principalIdele₃ k u) : AdicCompletionAt v) = v.valuation k (u : k) := by
  rw [ideleComponent_principalIdele]; exact val_alg v _
lemma chevalley_congruence_units {n : ℕ} (hn : 0 < n) : ∃ Z : Subgroup (IdeleGroup₂ k), IsOpen (Z : Set (IdeleGroup₂ k)) ∧ ContainsInfiniteIdeles Z ∧ Z ≤ UnitIdelesOutside ∅ ∧
    ∀ u, principalIdele₃ k u ∈ Z → ∃ b, principalIdele₃ k b ∈ UnitIdelesOutside ∅ ∧ u = b ^ n := by
  obtain ⟨T, -, hT⟩ := chevalley' IdelicClassFields.chebotarev_holds₂ k ∅ ∅ n hn
  refine ⟨UnitIdelesOutside ∅ ⊓ ⨅ t : T, (HigherUnitGroup t.1 (-1)).comap (evI t.1), ?_, ?_, inf_le_left, ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (isOpen_unitIdelesOutside _).inter (isOpen_iInter_of_finite fun t => open_comap (isOpen_higherUnitGroup _ _))
  · exact fun x => ⟨containsInfiniteIdeles_unitIdeles _ x, Subgroup.mem_iInf.2 fun t => by
      rw [Subgroup.mem_comap, show evI t.1 ((x, 1) : IdeleGroup₂ k) = 1 from rfl]; exact one_mem _⟩
  · intro u hu
    obtain ⟨b, h1, h2⟩ := hT u (fun v _ => by
        rw [← valued_finiteComponent_principalIdele]; exact mem_unitIdelesOutside_iff.1 hu.1 v (by simp)) fun t ht => by
      have := (Subgroup.mem_iInf.1 hu.2 ⟨t, ht⟩).2
      refine lt_of_le_of_lt ?_ (show WithZero.exp (-1 : ℤ) < 1 by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num))
      rw [ideleComponent_principalIdele] at this
      rwa [← val_alg t ((u : k) - 1), map_sub, map_one]
    exact ⟨b, mem_unitIdelesOutside_iff.2 fun v _ => by rw [valued_finiteComponent_principalIdele]; exact h1 v (by simp), h2⟩
def RR (k : Fld) [NumberField k] : Set (IdeleGroup₂ k) := {a | a.1 = 1 ∧ a ∈ UnitIdelesOutside ∅}
lemma isCompact_finiteUnitIdeles : IsCompact (RR k) := by
  have : T2Space (FiniteAdeleRing (𝓞 k) k) := inferInstanceAs (T2Space (RestrictedProduct _ _ _))
  have h : IsCompact {c : (FiniteAdeleRing (𝓞 k) k)ˣ | (∀ v, Valued.v (c.val v) ≤ 1) ∧
      ∀ v, Valued.v ((c⁻¹).val v) ≤ 1} :=
    (((Homeomorph.refl _).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
      Units.isClosedEmbedding_embedProduct).isCompact_preimage (cpt_int.prod cpt_int)
  refine (h.image (f := fun c => ((1, c) : IdeleGroup₂ k)) (by fun_prop)).of_isClosed_subset ?_ ?_
  · exact (isClosed_eq continuous_fst continuous_const).inter (Subgroup.isClosed_of_isOpen _ (isOpen_unitIdelesOutside _))
  · rintro a ⟨h1, h2⟩
    refine ⟨a.2, ⟨fun v => (mem_unitIdelesOutside_iff.1 h2 v (by simp)).le, fun v => ?_⟩, Prod.ext h1.symm rfl⟩
    have := mem_unitIdelesOutside_iff.1 (inv_mem h2) v (by simp)
    exact this.le
lemma idele_eq_one_of_mem_open_subgroups_le {y : IdeleGroup₂ k} (h1 : y.1 = 1) {Z₀ : Subgroup (IdeleGroup₂ k)} (o : IsOpen (Z₀ : Set (IdeleGroup₂ k))) (i : ContainsInfiniteIdeles Z₀)
    (h : ∀ Z : Subgroup (IdeleGroup₂ k), IsOpen (Z : Set (IdeleGroup₂ k)) → ContainsInfiniteIdeles Z → Z ≤ Z₀ → y ∈ Z) : y = 1 := by
  refine idele_ext₂ h1 fun v => ?_
  by_contra hn
  obtain ⟨m, hm⟩ := exists_higherUnitGroup_subset (v := v) (s := {evI v y}ᶜ) (isOpen_compl_singleton.mem_nhds fun e => hn (by
    rw [map_one]; exact e.symm))
  have := h (Z₀ ⊓ (HigherUnitGroup v m).comap (evI v)) (o.inter (open_comap (isOpen_higherUnitGroup v m)))
    (fun x => ⟨i x, containsInfiniteIdeles_comap v _ x⟩) inf_le_left
  exact hm this.2 rfl
lemma idele_eq_one_of_mem_open_finiteIndex {y : IdeleGroup₂ k} (h1 : y.1 = 1) (hU : y ∈ UnitIdelesOutside ∅)
    (h : ∀ Z : Subgroup (IdeleGroup₂ k), IsOpen (Z : Set (IdeleGroup₂ k)) → ContainsInfiniteIdeles Z → Z.FiniteIndex → y ∈ Z) : y = 1 := by
  refine idele_ext₂ h1 fun v => ?_
  by_contra hn
  obtain ⟨m, hm⟩ := exists_higherUnitGroup_subset (v := v) (s := {evI v y}ᶜ) (isOpen_compl_singleton.mem_nhds fun e => hn (by
    rw [map_one]; exact e.symm))
  obtain ⟨U, u1, u2, u3⟩ := exists_isOpen_finiteIndex_inf_localUnitGroup_le (isOpen_higherUnitGroup v m)
  have := h (U.comap (evI v)) (open_comap u1) (containsInfiniteIdeles_comap v _)
    ⟨by rw [Subgroup.index_comap]; exact (inferInstance : (U.subgroupOf _).FiniteIndex).index_ne_zero⟩
  exact hm (u3 _ this (mem_localUnitGroup_iff_valued.2 (mem_unitIdelesOutside_iff.1 hU v (by simp)))) rfl
lemma mem_unitIdeles_of_pow_eq_one {y : IdeleGroup₂ k} {l : ℕ} (hl : l ≠ 0) (h : y ^ l = 1) : y ∈ UnitIdelesOutside ∅ := mem_unitIdelesOutside_iff.2 fun v _ => by
  have : Valued.v (evI v y : AdicCompletionAt v) ^ l = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, h]; simp
  exact (pow_eq_one_iff_of_nonneg zero_le' hl).1 this
variable (hk : IsEmpty {w : InfinitePlace k // w.IsReal})
include hk
lemma phi_inf' (x) : globalArtinMap k (x, 1) = 1 := by
  obtain ⟨x, z⟩ := x
  rw [Subsingleton.elim x 1]
  exact (globalArtinMap_spec IdelicClassFields.classFieldTheoryStatements_holds.gr k).2.2.2 z
lemma phi_fp (a : IdeleGroup₂ k) : globalArtinMap k (fp a) = globalArtinMap k a := by
  conv_rhs => rw [fp_mul_inf a, map_mul, phi_inf' hk, one_mul]
lemma artinMap_finitePart_principalIdele (u : kˣ) : globalArtinMap k (fp (principalIdele₃ k u)) = 1 := by
  rw [phi_fp hk]; exact (IdelicClassFields.classFieldTheoryStatements_holds.gr k).2.1 u
theorem exists_finitePart_eq_principal_mul_pow {n : ℕ} (hn : 0 < n) {b : IdeleGroup₂ k} (hb : globalArtinMap k b = 1) : ∃ u, ∃ e : IdeleGroup₂ k, e ∈ RR k ∧
    globalArtinMap k e = 1 ∧ fp b = fp (principalIdele₃ k u) * e ^ n := by
  obtain ⟨Z₀, o0, i0, -, c0⟩ := chevalley_congruence_units (k := k) hn
  obtain ⟨u, z, hz, rfl⟩ := ker_mem o0 hb
  have hu : globalArtinMap k (fp z) = 1 := by
    rw [map_mul, (IdelicClassFields.classFieldTheoryStatements_holds.gr k).2.1, one_mul] at hb
    rw [phi_fp hk, hb]
  have hz' : fp z ∈ Z₀ := (fp_mem i0).2 hz
  let ι := {Z : Subgroup (IdeleGroup₂ k) // IsOpen (Z : Set (IdeleGroup₂ k)) ∧ ContainsInfiniteIdeles Z ∧ Z ≤ Z₀}
  let A : ι → Set (IdeleGroup₂ k) := fun Z => RR k ∩ ({x | globalArtinMap k x = 1} ∩ {x | x ^ n * (fp z)⁻¹ ∈ Z.1})
  have hcl : ∀ Z : ι, IsClosed ({x | globalArtinMap k x = 1} ∩ {x | x ^ n * (fp z)⁻¹ ∈ Z.1}) := fun Z =>
    (isClosed_eq (globalArtinMap_spec IdelicClassFields.classFieldTheoryStatements_holds.gr k).1 continuous_const).inter
      ((Subgroup.isClosed_of_isOpen _ Z.2.1).preimage (by fun_prop))
  have hne : ∀ Z, (A Z).Nonempty := fun Z => by
    obtain ⟨a, z', hz1, e⟩ := ker_mem Z.2.1 hu
    have e2 : fp (principalIdele₃ k a) = fp z * (fp z')⁻¹ := by
      rw [show fp z = fp (principalIdele₃ k a) * fp z' by rw [← fp_fp z, e, map_mul], mul_inv_cancel_right]
    have m : principalIdele₃ k a ∈ Z₀ := (fp_mem i0).1 (by
      rw [e2]; exact Z₀.mul_mem hz' (Z₀.inv_mem ((fp_mem i0).2 (Z.2.2.2 hz1))))
    obtain ⟨c, hc, rfl⟩ := c0 a m
    refine ⟨fp (principalIdele₃ k c), ⟨rfl, (fp_mem (containsInfiniteIdeles_unitIdeles _)).2 hc⟩, artinMap_finitePart_principalIdele hk c, ?_⟩
    change fp (principalIdele₃ k c) ^ n * (fp z)⁻¹ ∈ Z.1
    rw [← map_pow, ← map_pow, e2, mul_comm, inv_mul_cancel_left]
    exact Z.1.inv_mem ((fp_mem Z.2.2.1).2 hz1)
  have hd : Directed (· ⊇ ·) A := fun Z Z' =>
    ⟨⟨Z.1 ⊓ Z'.1, Z.2.1.inter Z'.2.1, fun x => ⟨Z.2.2.1 x, Z'.2.2.1 x⟩, inf_le_left.trans Z.2.2.2⟩,
      fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩, fun x hx => ⟨hx.1, hx.2.1, hx.2.2.2⟩⟩
  have : Nonempty ι := ⟨⟨Z₀, o0, i0, le_rfl⟩⟩
  obtain ⟨e, he⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A hd hne
    (fun Z => isCompact_finiteUnitIdeles.inter_right (hcl Z)) (fun Z => isCompact_finiteUnitIdeles.isClosed.inter (hcl Z))
  have he' := Set.mem_iInter.1 he
  obtain ⟨r, p, -⟩ := he' ⟨Z₀, o0, i0, le_rfl⟩
  refine ⟨u, e, r, p, ?_⟩
  have : e ^ n * (fp z)⁻¹ = 1 := idele_eq_one_of_mem_open_subgroups_le (by simp [r.1, fp_apply]) o0 i0 fun Z a b c => (he' ⟨Z, a, b, c⟩).2.2
  rw [map_mul, ← mul_inv_eq_one.1 this]
theorem exists_finitePart_eq_principal_of_pow_eq {l : ℕ} (hl : 0 < l) {b : IdeleGroup₂ k} (hb : globalArtinMap k b = 1) {a : kˣ} (ea : fp b ^ l = fp (principalIdele₃ k a)) :
    ∃ u, fp b = fp (principalIdele₃ k u) := by
  obtain ⟨Z₀, o0, i0, -, c0⟩ := chevalley_congruence_units (k := k) hl
  obtain ⟨u, z, hz, rfl⟩ := ker_mem o0 hb
  have hz' : fp z ∈ Z₀ := (fp_mem i0).2 hz
  have hu : globalArtinMap k (fp z) = 1 := by
    rw [map_mul, (IdelicClassFields.classFieldTheoryStatements_holds.gr k).2.1, one_mul] at hb
    rw [phi_fp hk, hb]
  have e1 : fp (principalIdele₃ k (a * (u⁻¹) ^ l)) = fp z ^ l := by
    rw [map_mul, map_mul, map_pow, map_pow, ← ea, map_mul, mul_pow, map_inv, map_inv, inv_pow,
      mul_comm (fp (principalIdele₃ k u) ^ l), mul_inv_cancel_right]
  obtain ⟨e, -, he⟩ := c0 _ ((fp_mem i0).1 (by rw [e1]; exact Z₀.pow_mem hz' l))
  let z₁ : IdeleGroup₂ k := fp z * (fp (principalIdele₃ k e))⁻¹
  have f1 : fp z₁ = z₁ := fp_of (by simp [z₁, fp_apply])
  have p1 : globalArtinMap k z₁ = 1 := by simp [z₁, hu, artinMap_finitePart_principalIdele hk]
  have q1 : z₁ ^ l = 1 := by
    rw [mul_pow, inv_pow, ← e1, he, map_pow, map_pow, mul_inv_cancel]
  have : NeZero l := ⟨hl.ne'⟩
  have claim : ∀ B : Subgroup (IdeleGroup₂ k), IsOpen (B : Set (IdeleGroup₂ k)) → ContainsInfiniteIdeles B → B.FiniteIndex →
      ∃ ζ : rootsOfUnity l k, z₁ * (fp (principalIdele₃ k (ζ : kˣ)))⁻¹ ∈ B := fun B ob ib fb => by
    obtain ⟨Z₁, o1, i1, -, c1⟩ := chevalley_congruence_units (k := k) (n := B.index * l)
      (Nat.mul_pos (Nat.pos_of_ne_zero fb.index_ne_zero) hl)
    obtain ⟨c, z', hz1, e⟩ := ker_mem (Z := B ⊓ Z₁) (by rw [Subgroup.coe_inf]; exact ob.inter o1) p1
    have e2 : z₁ = fp (principalIdele₃ k c) * fp z' := by rw [← f1, e, map_mul]
    have e3 : fp (principalIdele₃ k (c ^ l)) = (fp z' ^ l)⁻¹ := by
      rw [map_pow, map_pow, eq_inv_iff_mul_eq_one, ← mul_pow, ← e2, q1]
    obtain ⟨f, -, hf⟩ := c1 _ ((fp_mem i1).1 (by
      rw [e3]; exact Z₁.inv_mem (Z₁.pow_mem ((fp_mem i1).2 hz1.2) l)))
    have hz : (c * (f ^ B.index)⁻¹) ^ l = 1 := by
      rw [mul_pow, hf, inv_pow, ← pow_mul, mul_inv_cancel]
    refine ⟨⟨_, (mem_rootsOfUnity _ _).2 hz⟩, ?_⟩
    have : z₁ * (fp (principalIdele₃ k (c * (f ^ B.index)⁻¹)))⁻¹ = fp z' * (fp (principalIdele₃ k f)) ^ B.index := by
      rw [e2, map_mul, map_mul, map_inv, map_inv, map_pow, map_pow]
      have : ∀ A W F : IdeleGroup₂ k, A * W * (A * F⁻¹)⁻¹ = W * F := fun A W F => by
        rw [mul_inv, inv_inv, mul_comm A W, mul_assoc, mul_inv_cancel_left]
      exact this _ _ _
    change _ * (fp (principalIdele₃ k (c * (f ^ B.index)⁻¹)))⁻¹ ∈ B
    rw [this]
    exact B.mul_mem ((fp_mem ib).2 hz1.1) (Subgroup.pow_index_mem _ _)
  have : ∃ ζ : rootsOfUnity l k, ∀ B : Subgroup (IdeleGroup₂ k), IsOpen (B : Set (IdeleGroup₂ k)) → ContainsInfiniteIdeles B → B.FiniteIndex →
      z₁ * (fp (principalIdele₃ k (ζ : kˣ)))⁻¹ ∈ B := by
    by_contra hno
    push Not at hno
    choose B ob ib fb hB using hno
    have : ∀ ζ, (B ζ).FiniteIndex := fb
    obtain ⟨ζ, h⟩ := claim (⨅ ζ, B ζ) (by
      rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite ob)
      (fun x => Subgroup.mem_iInf.2 fun ζ => ib ζ x) ⟨Subgroup.index_iInf_ne_zero fun ζ => (fb ζ).index_ne_zero⟩
    exact hB ζ (Subgroup.mem_iInf.1 h ζ)
  obtain ⟨ζ, hζ⟩ := this
  have hz1 : (ζ : kˣ) ^ l = 1 := (mem_rootsOfUnity _ _).1 ζ.2
  have y1 : z₁ * (fp (principalIdele₃ k (ζ : kˣ)))⁻¹ = 1 := idele_eq_one_of_mem_open_finiteIndex (by simp [z₁, fp_apply]) (mem_unitIdeles_of_pow_eq_one hl.ne' (by
    rw [mul_pow, q1, inv_pow, ← map_pow, ← map_pow, hz1]; simp)) hζ
  refine ⟨u * ζ * e, ?_⟩
  have y2 : fp z = fp (principalIdele₃ k ζ) * fp (principalIdele₃ k e) := by
    rw [← mul_inv_eq_one.1 y1]; simp [z₁]
  simp only [map_mul, y2, mul_assoc]
end
end IdelicGaloisModules
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace IdelicGaloisModules
section
variable {k : Fld} [NumberField k]
theorem cpt_cov' : ∃ C : Set (IdeleGroup₂ k), IsCompact C ∧
    ∀ a, ∃ c ∈ C, ∃ u x, a = c * (principalIdele₃ k u * (x, 1)) := by
  obtain ⟨X, hX⟩ := IdelicClassFields.B.idele_fin' (E := k)
  have : T2Space (FiniteAdeleRing (𝓞 k) k) := inferInstanceAs (T2Space (RestrictedProduct _ _ _))
  have h : IsCompact {c : (FiniteAdeleRing (𝓞 k) k)ˣ | (∀ v, Valued.v (c.val v) ≤ 1) ∧
      ∀ v, Valued.v ((c⁻¹).val v) ≤ 1} :=
    (((Homeomorph.refl _).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
      Units.isClosedEmbedding_embedProduct).isCompact_preimage (cpt_int.prod cpt_int)
  refine ⟨_, (h.prod X.finite_toSet.isCompact).image (f := fun p => ((1, p.1 * p.2) : IdeleGroup₂ k)) (by fun_prop),
    fun a => ?_⟩
  obtain ⟨z, hz, u, e⟩ := hX a.2
  refine ⟨_, ⟨(_, z), ⟨⟨fun v => (e v).le, fun v => ?_⟩, hz⟩, rfl⟩, u, (principalIdele₃ k u).1⁻¹ * a.1, Prod.ext (by simp) ?_⟩
  · exact ((map_inv (vl v) _).trans (by rw [e v, inv_one])).le
  · change a.2 = _ * z * (FiniteAdeleRing.unitEmbedding (𝓞 k) k u * 1)
    simp [mul_comm, mul_left_comm]
theorem phi_surj' (hk : IsEmpty {w : InfinitePlace k // w.IsReal}) (g : Gal k) : ∃ a, globalArtinMap k a = toAb g := by
  obtain ⟨C, c1, c2⟩ := cpt_cov' (k := k)
  obtain ⟨a, -, e⟩ := dense_phi IdelicClassFields.classFieldTheoryStatements_holds (c1.image (globalArtinMap_spec IdelicClassFields.classFieldTheoryStatements_holds.gr k).1).isClosed (fun a => by
    obtain ⟨c, hc', u, x, rfl⟩ := c2 a
    exact ⟨c, hc', by rw [map_mul, map_mul, phi_inf' hk, (IdelicClassFields.classFieldTheoryStatements_holds.gr k).2.1, mul_one, mul_one]⟩) g
  exact ⟨a, e⟩
end
variable {l : ℕ} (E : Dat l) (O : Obj E)
theorem noReal : IsEmpty {w : InfinitePlace E.K // w.IsReal} := ⟨fun w => by
  have hl := E.prime.two_le
  obtain ⟨ζ, hζ⟩ := IdelicClassFields.K.ex_prim (by positivity) E.mu
  let φ := InfinitePlace.embedding_of_isReal w.2
  have h1 : (φ ζ) ^ (l ^ 2) = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  have h2 : (φ ζ) ^ 2 = 1 := by
    have : |φ ζ| = 1 := by
      have := congrArg abs h1
      rwa [abs_pow, abs_one, pow_eq_one_iff_of_nonneg (abs_nonneg _) (by positivity)] at this
    rw [← sq_abs, this, one_pow]
  have h3 : ζ ^ 2 = 1 := φ.injective (by rw [map_pow, h2, map_one])
  have := Nat.le_of_dvd (by norm_num) (hζ.dvd_of_pow_eq_one _ h3)
  nlinarith⟩
abbrev jm (a : IdeleGroup₂ E.K) : ActionModule O.aJ := ActionModule.mk _ a.2
variable {E}
lemma val_Φ (a : IdeleGroup₂ E.K) : (O.Φ (jm E O a)).val = globalArtinMap E.K a := by
  rw [O.hΦ]; exact phi_fp (noReal E) a
theorem f_Φ_surj : Function.Surjective O.Φ := fun x => by
  obtain ⟨g, hg⟩ := toAb_surj x.val
  obtain ⟨a, ha⟩ := phi_surj' (noReal E) g
  exact ⟨jm E O a, ActionModule.ext (by rw [val_Φ, ha, hg])⟩
lemma mem_U {e : IdeleGroup₂ E.K} (h : e ∈ UnitIdelesOutside ∅) : jm E O e ∈ O.U :=
  (O.hU _).2 fun w _ => mem_localUnitGroup_iff_valued.2 (mem_unitIdelesOutside_iff.1 h w (by simp))
lemma ideleModuleMap_mul (a b : IdeleGroup₂ E.K) : jm E O (a * b) = jm E O a + jm E O b := rfl
lemma reciprocity_principalIdele_eq_zero (u : E.Kˣ) : O.Φ (jm E O (principalIdele₃ E.K u)) = 0 :=
  ActionModule.ext (by rw [val_Φ]; exact (IdelicClassFields.classFieldTheoryStatements_holds.gr E.K).2.1 u)
theorem f_fin : Finite (ActionModule O.aX ⧸ O.U.map O.Φ) := by
  let Z : Subgroup (IdeleGroup₂ E.K) := UnitIdelesOutside ∅ ⊔ (principalIdele₃ E.K).range
  have ho : IsOpen (Z : Set (IdeleGroup₂ E.K)) := Subgroup.isOpen_mono le_sup_left (isOpen_unitIdelesOutside _)
  have : Z.FiniteIndex := (IdelicClassFields.openSub _ Z ho).2.2.1 le_sup_right
  let f : IdeleGroup₂ E.K → ActionModule O.aX ⧸ O.U.map O.Φ := fun a => Submodule.Quotient.mk (O.Φ (jm E O a))
  have hZ : ∀ a ∈ Z, f a = 0 := fun a ha => by
    obtain ⟨z, hz, _, ⟨u, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 ha
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    rw [ideleModuleMap_mul, map_add, reciprocity_principalIdele_eq_zero, add_zero]
    exact ⟨_, mem_U O hz, rfl⟩
  have hf : ∀ a b, f (a * b) = f a + f b := fun a b => by
    simp only [f, ideleModuleMap_mul, map_add]; rfl
  refine Finite.of_surjective (fun q : IdeleGroup₂ E.K ⧸ Z => f q.out) fun y => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨b, rfl⟩ := f_Φ_surj O x
  let a : IdeleGroup₂ E.K := (1, b.val)
  refine ⟨(a : IdeleGroup₂ E.K ⧸ Z), ?_⟩
  have h : (a : IdeleGroup₂ E.K ⧸ Z).out⁻¹ * a ∈ Z := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have e : f a = f (a : IdeleGroup₂ E.K ⧸ Z).out := by
    conv_lhs => rw [← mul_inv_cancel_left (a : IdeleGroup₂ E.K ⧸ Z).out a, hf, hZ _ h, add_zero]
  exact e.symm
lemma dv (b : ActionModule O.aJ) (h : O.Φ b = 0) : ∃ a, ∃ b' ∈ O.U, O.Φ b' = 0 ∧ b = O.κ a + l • b' := by
  have h1 : globalArtinMap E.K (1, b.val) = 1 := by rw [← O.hΦ, h]; rfl
  obtain ⟨u, e, ⟨e1, e2⟩, e3, e4⟩ := exists_finitePart_eq_principal_mul_pow (noReal E) E.prime.pos h1
  refine ⟨ActionModule.mk _ u, jm E O e, mem_U O e2, ActionModule.ext (by rw [val_Φ, e3]; rfl), ActionModule.ext ?_⟩
  rw [ActionModule.val_add, ActionModule.val_nsmul, O.hκ]
  exact congrArg Prod.snd e4
theorem reciprocityKer_divisible_mod_principal : ∀ b ∈ O.U, O.Φ b = 0 → ∃ a, ∃ b' ∈ O.U, O.Φ b' = 0 ∧ b = O.κ a + l • b' :=
  fun b _ h => dv O b h
theorem f_div : ∀ b, O.Φ b = 0 → ∃ a b', O.Φ b' = 0 ∧ b = O.κ a + l • b' := fun b h => by
  obtain ⟨a, b', -, h1, h2⟩ := dv O b h
  exact ⟨a, b', h1, h2⟩
theorem mem_range_principal_of_nsmul_eq : ∀ b a, O.Φ b = 0 → l • b = O.κ a → b ∈ LinearMap.range O.κ := fun b a h e => by
  have h1 : globalArtinMap E.K (1, b.val) = 1 := by rw [← O.hΦ, h]; rfl
  have e2 : (l • b).val = (O.κ a).val := congrArg ActionModule.val e
  rw [ActionModule.val_nsmul, O.hκ] at e2
  obtain ⟨u, hu⟩ := exists_finitePart_eq_principal_of_pow_eq (noReal E) (l := l) E.prime.pos h1 (a := a.val) (Prod.ext (by simp [fp_apply]) (by
    simpa [fp_apply] using e2))
  exact ⟨ActionModule.mk _ u, ActionModule.ext (by rw [O.hκ]; exact (congrArg Prod.snd hu).symm)⟩
end IdelicGaloisModules
end GaloisCohomology
end GaloisLiftingCohomology
namespace GaloisLiftingCohomology
namespace GaloisCohomology
variable {l : ℕ} (E : Dat l) (O : Obj E)
theorem f_Φ_surj : Function.Surjective O.Φ := IdelicGaloisModules.f_Φ_surj O
theorem f_fin : Finite (ActionModule O.aX ⧸ O.U.map O.Φ) := IdelicGaloisModules.f_fin O
theorem reciprocityKer_divisible_mod_range : ∀ b ∈ O.U, O.Φ b = 0 → ∃ a, ∃ b' ∈ O.U, O.Φ b' = 0 ∧ b = O.κ a + l • b' := IdelicGaloisModules.reciprocityKer_divisible_mod_principal O
theorem f_div : ∀ b, O.Φ b = 0 → ∃ a b', O.Φ b' = 0 ∧ b = O.κ a + l • b' := IdelicGaloisModules.f_div O
theorem mem_range_of_reciprocity_zero_of_nsmul : ∀ b a, O.Φ b = 0 → l • b = O.κ a → b ∈ LinearMap.range O.κ := IdelicGaloisModules.mem_range_principal_of_nsmul_eq O
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace IdelicGaloisModules
section
variable {k : Fld} [NumberField k]
lemma principalIdele_realComponent (u : kˣ) (w : {w : InfinitePlace k // w.IsReal}) :
    (((principalIdele₃ k u).1.1 w : ℝˣ) : ℝ) = InfinitePlace.embedding_of_isReal w.2 (u : k) := rfl
theorem exists_unit_neg_at_pos_elsewhere (w₀ : {w : InfinitePlace k // w.IsReal}) : ∃ u : kˣ,
    InfinitePlace.embedding_of_isReal w₀.2 (u : k) < 0 ∧
      ∀ w ≠ w₀, 0 < InfinitePlace.embedding_of_isReal w.2 (u : k) := by
  let Z : Subgroup (IdeleGroup₂ k) :=
    { carrier := {a | ∃ u : kˣ, ∀ w, 0 < ((a.1.1 w : ℝˣ) : ℝ) * (((principalIdele₃ k u).1.1 w : ℝˣ) : ℝ)}
      one_mem' := ⟨1, fun w => by simp⟩
      mul_mem' := fun {a b} ⟨u, hu⟩ ⟨u', hu'⟩ => ⟨u * u', fun w => by
        have := mul_pos (hu w) (hu' w)
        simp only [Prod.fst_mul, Pi.mul_apply, Units.val_mul, map_mul] at this ⊢
        nlinarith⟩
      inv_mem' := fun {a} ⟨u, hu⟩ => ⟨u⁻¹, fun w => by
        have := hu w
        simp only [Prod.fst_inv, Pi.inv_apply, Units.val_inv_eq_inv_val, map_inv] at this ⊢
        rw [← mul_inv]; exact inv_pos.2 this⟩ }
  have ho : IsOpen (Z : Set (IdeleGroup₂ k)) := by
    have : (Z : Set (IdeleGroup₂ k)) = ⋃ u : kˣ, ⋂ w, {a : IdeleGroup₂ k | 0 < ((a.1.1 w : ℝˣ) : ℝ) * (((principalIdele₃ k u).1.1 w : ℝˣ) : ℝ)} := by
      ext a; simp [Z]
    rw [this]
    exact isOpen_iUnion fun u => isOpen_iInter_of_finite fun w => isOpen_lt continuous_const
      ((Units.continuous_val.comp ((continuous_apply w).comp (continuous_fst.comp continuous_fst))).mul
        continuous_const)
  have hZ := IdelicClassFields.wa k Z ∅ ho (by rintro _ ⟨u, rfl⟩; exact ⟨u, fun w => mul_self_pos.2 (Units.ne_zero _)⟩)
    fun v _ b => ⟨1, fun w => by simp [(isLocalIdeleAt_localIdele v b).1]⟩
  let t : IdeleGroup₂ k := ((fun w => if w = w₀ then -1 else 1, 1), 1)
  obtain ⟨u, hu⟩ := (hZ ▸ Subgroup.mem_top t : t ∈ Z)
  refine ⟨u, ?_, fun w hw => ?_⟩
  · have := hu w₀; simp [t, principalIdele_realComponent] at this; linarith
  · have := hu w; simpa [t, hw, principalIdele_realComponent] using this
end
lemma sq_real {z : ℂ} (hz : z ≠ 0) {r : ℝ} (h : z ^ 2 = r) : (starRingEnd ℂ z = z ↔ 0 < r) := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h1 h2
  rw [Complex.conj_eq_iff_im]
  constructor
  · intro e
    rw [e] at h1
    have : z.re ≠ 0 := fun e' => hz (Complex.ext e' e)
    have := mul_self_pos.2 this
    linarith
  · intro hr
    by_contra e
    have : z.re = 0 := by
      rcases mul_eq_zero.1 (show z.re * z.im * 2 = 0 by linarith) with h | h
      · exact (mul_eq_zero.1 h).resolve_right e
      · norm_num at h
    rw [this] at h1
    nlinarith [mul_self_nonneg z.im]
lemma eq_one_or_eq_of_mem_zpowers_of_mul_self {A : Type} [Group A] {γ x : A} (h : γ * γ = 1) (hx : x ∈ Subgroup.zpowers γ) : x = 1 ∨ x = γ := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
  · left; rw [zpow_mul, zpow_two, h, one_zpow]
  · right; rw [zpow_add, zpow_mul, zpow_two, h, one_zpow, one_mul, zpow_one]
lemma pm {β : Qb} {g : G} (h : g (β ^ 2) = β ^ 2) : g β = β ∨ g β = -β := by
  rw [map_pow] at h
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h
end IdelicGaloisModules
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace IdelicGaloisModules
variable {l : ℕ} {E : Dat l} (O : Obj E)
lemma gal_extensionField_le_gal_baseField : Gal E.K ≤ Gal E.F := Gal_anti E.gal.1
def sqrtSignCharacter (E' : Fld) (β : Qb) (hβ : β ≠ 0) (h : ∀ g ∈ Gal E', g (β ^ 2) = β ^ 2) : Gal E' →* ℤˣ where
  toFun g := if (g : G) β = β then 1 else -1
  map_one' := by simp
  map_mul' g g' := by
    have ne : -β ≠ β := fun e => hβ (by linear_combination -e / 2)
    have h1 := pm (h g g.2)
    have h2 := pm (h g' g'.2)
    simp only [Subgroup.coe_mul, AlgEquiv.mul_apply]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2, map_neg, ne]
lemma sqrtSignCharacter_eq_one_iff {E' : Fld} {β : Qb} {hβ h} (g : Gal E') : sqrtSignCharacter E' β hβ h g = 1 ↔ (g : G) β = β := by
  simp only [sqrtSignCharacter, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with e <;> simp [e]
lemma fix_iff {a b : G} {z : Qb} : a⁻¹ z = b⁻¹ z ↔ (b * a⁻¹) z = z := by
  constructor
  · intro e; rw [AlgEquiv.mul_apply, e, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  · intro e
    have := congrArg (⇑(b⁻¹ : G)) e
    rwa [← AlgEquiv.mul_apply, ← mul_assoc, inv_mul_cancel, one_mul] at this
variable (E) in
def emb (φ : InfinitePlace E.F → Qb →+* ℂ) (E' : Fld) (j : InfinitePlace E.F) (h : Gal E.F) : E' →+* ℂ :=
  ((φ j).comp ((h : G)⁻¹ : G).toAlgHom.toRingHom).comp (algebraMap E' Qb)
lemma emb_apply (φ : InfinitePlace E.F → Qb →+* ℂ) (E' : Fld) (j h) (z : E') :
    emb E φ E' j h z = φ j (((h : G)⁻¹ : G) (z : Qb)) := rfl
theorem f_ind : ∀ j₀ h₀, ∃ χ : (Subgroup.zpowers (E.p (h₀ * E.c j₀ * h₀⁻¹))).comap E.p →* ℤˣ,
    (∀ n, E.p n.1 = 1 → O.r n.1 = 0 → χ n = 1) ∧ ∀ x j h, x.1 = h * E.c j * h⁻¹ →
      (χ x = 1 ↔ ¬ (j = j₀ ∧ (E.p h = E.p h₀ ∨ E.p h = E.p (h₀ * E.c j₀)))) := by
  intro j₀ h₀
  set γ := E.p (h₀ * E.c j₀ * h₀⁻¹) with hγ
  set S := (Subgroup.zpowers γ).comap E.p with hS
  have hc2 : ∀ j, E.c j * E.c j = 1 := fun j => Subtype.ext (F.conj_sq (E.hc j))
  have γ2 : γ * γ = 1 := by
    rw [hγ, ← map_mul, show h₀ * E.c j₀ * h₀⁻¹ * (h₀ * E.c j₀ * h₀⁻¹) = h₀ * (E.c j₀ * E.c j₀) * h₀⁻¹ by group,
      hc2, mul_one, mul_inv_cancel, map_one]
  let S' : Subgroup G := S.map (Gal E.F).subtype
  have hKS : Gal E.K ≤ S' := fun g hg => ⟨⟨g, gal_extensionField_le_gal_baseField hg⟩, by
    show E.p _ ∈ Subgroup.zpowers γ
    rw [E.p_one.2 hg]; exact one_mem _, rfl⟩
  obtain ⟨E', fd', hE'⟩ := fld_of_sub S' E.fd hKS
  have : NumberField E' := TB9.nf E'
  have memS : ∀ g : Gal E.F, (g : G) ∈ Gal E' ↔ g ∈ S := fun g => by
    rw [hE']
    exact ⟨fun ⟨g', h1, h2⟩ => (Subtype.ext h2 : g' = g) ▸ h1, fun h => ⟨g, h, rfl⟩⟩
  have hF : E.F ≤ E' := fun z hz => mem_of_fixed fun g hg => by
    rw [hE'] at hg
    obtain ⟨g', -, rfl⟩ := hg
    exact mem_Gal.1 g'.2 z hz
  choose φ hφ1 hφ2 using E.hc
  have real : ∀ j (h : Gal E.F), h * E.c j * h⁻¹ ∈ S → ComplexEmbedding.IsReal (emb E φ E' j h) := by
    intro j h hx
    rw [ComplexEmbedding.isReal_iff]
    ext z
    rw [ComplexEmbedding.conjugate_coe_eq, emb_apply, ← hφ2]
    have fix : ((h * E.c j * h⁻¹ : Gal E.F) : G) z = z := mem_Gal.1 ((memS _).2 hx) z z.2
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply] at fix
    have := congrArg (⇑((h : G)⁻¹)) fix
    rw [← AlgEquiv.mul_apply ((h : G)⁻¹) (h : G), inv_mul_cancel, AlgEquiv.one_apply] at this
    rw [this]
  let W : ∀ j h, h * E.c j * h⁻¹ ∈ S → {w : InfinitePlace E' // w.IsReal} := fun j h hx =>
    ⟨InfinitePlace.mk (emb E φ E' j h), InfinitePlace.isReal_mk_iff.2 (real j h hx)⟩
  have hx₀ : h₀ * E.c j₀ * h₀⁻¹ ∈ S := Subgroup.mem_zpowers _
  obtain ⟨u, hu0, hu1⟩ := exists_unit_neg_at_pos_elsewhere (W j₀ h₀ hx₀)
  have hWv : ∀ j h hx, ((InfinitePlace.embedding_of_isReal (W j h hx).2 (u : E') : ℝ) : ℂ) =
      φ j (((h : G)⁻¹ : G) ((u : E') : Qb)) := fun j h hx => by
    rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal (real j h hx)]; rfl
  have hWe : ∀ j h hx, W j h hx = W j₀ h₀ hx₀ ↔ (j = j₀ ∧ (E.p h = E.p h₀ ∨ E.p h = E.p (h₀ * E.c j₀))) := by
    intro j h hx
    rw [Subtype.ext_iff]
    change InfinitePlace.mk _ = InfinitePlace.mk _ ↔ _
    rw [InfinitePlace.mk_eq_iff, ComplexEmbedding.isReal_iff.1 (real j h hx), or_self]
    constructor
    · intro e
      have ej : j = j₀ := by
        rw [← hφ1 j, ← hφ1 j₀]
        congr 1
        ext z
        have := RingHom.congr_fun e ⟨z, hF z.2⟩
        rw [emb_apply, emb_apply] at this
        simpa [mem_Gal.1 (inv_mem h.2) z z.2, mem_Gal.1 (inv_mem h₀.2) z z.2] using this
      subst ej
      refine ⟨rfl, ?_⟩
      have hm : h₀ * h⁻¹ ∈ S := (memS _).1 (mem_Gal.2 fun z hz => by
        have := RingHom.congr_fun e ⟨z, hz⟩
        rw [emb_apply, emb_apply] at this
        have := fix_iff.1 ((φ j).injective this)
        simpa using this)
      rcases eq_one_or_eq_of_mem_zpowers_of_mul_self γ2 hm with h1 | h1
      · left
        rw [map_mul, map_inv, mul_inv_eq_one] at h1; exact h1.symm
      · right
        rw [hγ, map_mul, map_mul, map_mul, map_inv, map_inv, mul_assoc] at h1
        have h2 := mul_left_cancel h1
        have h3 : (E.p (E.c j))⁻¹ = E.p (E.c j) :=
          inv_eq_of_mul_eq_one_right (by rw [← map_mul, hc2, map_one])
        rw [map_mul, ← inv_inv (E.p h), h2, mul_inv_rev, inv_inv, h3]
    · rintro ⟨rfl, hor⟩
      have hm : h₀ * h⁻¹ ∈ S := by
        show E.p (h₀ * h⁻¹) ∈ Subgroup.zpowers γ
        rcases hor with e | e
        · rw [map_mul, map_inv, e, mul_inv_cancel]; exact one_mem _
        · have : E.p (h₀ * h⁻¹) = γ⁻¹ := by
            rw [hγ, map_mul, map_inv, e]; simp [map_mul, map_inv, mul_inv_rev, mul_assoc]
          rw [this]; exact inv_mem (Subgroup.mem_zpowers γ)
      ext z
      rw [emb_apply, emb_apply]
      congr 1
      exact fix_iff.2 (by simpa using mem_Gal.1 ((memS _).2 hm) z z.2)
  let a : Qb := ((u : E') : Qb)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
  have ha0 : a ≠ 0 := by simp [a]
  have hβ0 : β ≠ 0 := fun e => ha0 (by rw [← hβ, e]; simp)
  have hfix : ∀ g ∈ Gal E', g (β ^ 2) = β ^ 2 := fun g hg => by rw [hβ]; exact mem_Gal.1 hg a (u : E').2
  let χ0 := sqrtSignCharacter E' β hβ0 hfix
  let ι : S →* Gal E' :=
    { toFun := fun x => ⟨x.1.1, (memS x.1).2 x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  refine ⟨χ0.comp ι, fun n hn hr => ?_, fun x j h hx => ?_⟩
  · have hK : (n.1 : G) ∈ Gal E.K := E.p_one.1 hn
    have hab : toAb (⟨(n.1 : G), hK⟩ : Gal E.K) = 1 := by
      have := congrArg ActionModule.val hr
      simpa [Obj.r, hK, ActionModule.val_mk, ActionModule.val_zero] using this
    have hle : Gal E.K ≤ Gal E' := hE' ▸ hKS
    let χK : Gal E.K →* ℤˣ := χ0.comp (Subgroup.inclusion hle)
    let N : Fld := IntermediateField.adjoin ℚ {β}
    have : FiniteDimensional ℚ N :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral β)
    have ho : IsOpen (χK.ker : Set (Gal E.K)) := Subgroup.isOpen_mono (H₁ := (Gal N).subgroupOf (Gal E.K))
      (fun g hg => (sqrtSignCharacter_eq_one_iff (E' := E') (hβ := hβ0) (h := hfix) (Subgroup.inclusion hle g)).2
        (mem_Gal.1 hg β (IntermediateField.mem_adjoin_simple_self ℚ β)))
      ((isOpen_Gal N).preimage continuous_subtype_val)
    have hc : (commutator (Gal E.K)).topologicalClosure ≤ χK.ker :=
      Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker χK)
        (Subgroup.isClosed_of_isOpen _ ho)
    have h2 := hc ((toAb_eq (a := (⟨(n.1 : G), hK⟩ : Gal E.K)) (b := 1)).1
      (hab.trans (toAb_one (H := Gal E.K)).symm))
    rw [MonoidHom.mem_ker, mul_one, map_inv, inv_eq_one] at h2
    exact h2
  · have hxS : h * E.c j * h⁻¹ ∈ S := hx ▸ x.2
    change χ0 (ι x) = 1 ↔ _
    rw [sqrtSignCharacter_eq_one_iff, ← hWe j h hxS]
    change ((x.1 : Gal E.F) : G) β = β ↔ _
    rw [hx]
    have e1 : ∀ y : Qb, (h : G) y = β ↔ y = ((h : G)⁻¹ : G) β := fun y =>
      ⟨fun e => by rw [← e, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply],
        fun e => by rw [e, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply]
    rw [e1, ← (φ j).injective.eq_iff, hφ2]
    set z := φ j (((h : G)⁻¹ : G) β)
    have hz : z ≠ 0 := by simpa [z] using hβ0
    have hz2 : z ^ 2 = ((InfinitePlace.embedding_of_isReal (W j h hxS).2 (u : E') : ℝ) : ℂ) := by
      rw [hWv j h hxS]; simp only [z]; rw [← map_pow, ← map_pow, hβ]
    rw [sq_real hz hz2]
    have cw : ∀ w w' : {w : InfinitePlace E' // w.IsReal}, w = w' →
        InfinitePlace.embedding_of_isReal w.2 (u : E') = InfinitePlace.embedding_of_isReal w'.2 (u : E') := by
      rintro _ _ rfl; rfl
    constructor
    · intro hr e
      have := cw _ _ e
      linarith
    · intro e
      exact hu1 _ e
end IdelicGaloisModules
end GaloisCohomology
end GaloisLiftingCohomology
namespace GaloisLiftingCohomology
namespace GaloisCohomology
theorem f_ind {l} (E : Dat l) (O : Obj E) : ∀ j₀ h₀, ∃ χ : (Subgroup.zpowers (E.p (h₀ * E.c j₀ * h₀⁻¹))).comap E.p →* ℤˣ,
    (∀ n, E.p n.1 = 1 → O.r n.1 = 0 → χ n = 1) ∧ ∀ x j h, x.1 = h * E.c j * h⁻¹ →
      (χ x = 1 ↔ ¬ (j = j₀ ∧ (E.p h = E.p h₀ ∨ E.p h = E.p (h₀ * E.c j₀)))) := IdelicGaloisModules.f_ind O
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace IdelicGaloisModules
section
variable {A C : Type} [Group A] [CommGroup C] {H : Subgroup A} [H.FiniteIndex]
lemma sec_mem (f : A ⧸ H → A) (hf : ∀ q, (f q : A ⧸ H) = q) (g : A) (q : A ⧸ H) :
    (f q)⁻¹ * (g * f (g⁻¹ • q)) ∈ H := by
  apply QuotientGroup.eq.1
  rw [show ((g * f (g⁻¹ • q) : A) : A ⧸ H) = g • ((f (g⁻¹ • q) : A) : A ⧸ H) from rfl, hf, hf, smul_inv_smul]
lemma transfer_sec (φ : H →* C) (f : A ⧸ H → A) (hf : ∀ q, (f q : A ⧸ H) = q) (g : A) :
    letI := H.fintypeQuotientOfFiniteIndex
    φ.transfer g = ∏ q, φ ⟨(f q)⁻¹ * (g * f (g⁻¹ • q)), sec_mem f hf g q⟩ := by
  let Tr : H.LeftTransversal := ⟨Set.range f, Subgroup.isComplement_range_left hf⟩
  have key : ∀ q, (Tr.2.leftQuotientEquiv q : A) = f q :=
    fun q => Subgroup.IsComplement.leftQuotientEquiv_apply hf q
  rw [MonoidHom.transfer_def φ Tr g]
  refine Finset.prod_congr rfl fun q _ => congrArg φ (Subtype.ext ?_)
  simp only [Subgroup.smul_apply_eq_smul_apply_inv_smul, key, smul_eq_mul]
end
lemma transfer_equiv {A B C : Type} [Group A] [Group B] [CommGroup C] (e : A ≃* B) {HA : Subgroup A}
    {HB : Subgroup B} (hH : ∀ a, a ∈ HA ↔ e a ∈ HB) [HA.FiniteIndex] [HB.FiniteIndex] (φ : HA →* C)
    (ψ : HB →* C) (hφ : ∀ a (ha : a ∈ HA), ψ ⟨e a, (hH a).1 ha⟩ = φ ⟨a, ha⟩) (g : A) :
    ψ.transfer (e g) = φ.transfer g := by
  letI := HA.fintypeQuotientOfFiniteIndex
  letI := HB.fintypeQuotientOfFiniteIndex
  let fA : A ⧸ HA → A := fun q => q.out
  have hfA : ∀ q, (fA q : A ⧸ HA) = q := fun q => q.out_eq
  let m : A ⧸ HA → B ⧸ HB := fun q => (e (fA q) : B ⧸ HB)
  have hm : ∀ a : A, m (QuotientGroup.mk a) = QuotientGroup.mk (e a) := fun a => by
    show ((e (fA (QuotientGroup.mk a)) : B) : B ⧸ HB) = _
    apply QuotientGroup.eq.2
    rw [← map_inv, ← map_mul, ← hH]
    exact QuotientGroup.eq.1 (hfA _)
  have mi : Function.Injective m := fun q q' h => by
    rw [← hfA q, ← hfA q', QuotientGroup.eq, hH, map_mul, map_inv]
    exact QuotientGroup.eq.1 h
  have ms : Function.Surjective m := fun qb => by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective qb
    exact ⟨QuotientGroup.mk (e.symm b), by rw [hm, e.apply_symm_apply]⟩
  let fB : B ⧸ HB → B := fun qb => e (fA (Function.invFun m qb))
  have hfB : ∀ qb, (fB qb : B ⧸ HB) = qb := fun qb => Function.invFun_eq (ms qb)
  have fBm : ∀ q, fB (m q) = e (fA q) := fun q => by
    simp only [fB, Function.leftInverse_invFun mi q]
  have sm : ∀ q, (e g)⁻¹ • m q = m (g⁻¹ • q) := fun q => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    rw [hm, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, hm, smul_eq_mul, smul_eq_mul, map_mul, map_inv]
  rw [transfer_sec ψ fB hfB, transfer_sec φ fA hfA]
  refine (Fintype.prod_bijective m ⟨mi, ms⟩ _ _ fun q => ?_).symm
  have : (fB (m q))⁻¹ * (e g * fB ((e g)⁻¹ • m q)) = e ((fA q)⁻¹ * (g * fA (g⁻¹ • q))) := by
    rw [sm, fBm, fBm]; simp only [map_mul, map_inv]
  rw [← hφ _ (sec_mem fA hfA g q)]
  exact congrArg ψ (Subtype.ext this.symm)
end IdelicGaloisModules
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter IdelicClassFields.D
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace IdelicGaloisModules
theorem ab_sep {L : Fld} {y y' : Ab (Gal L)} (h : ∀ χ : Gal L →* ℂˣ, HasFiniteLevel₃ χ → ∀ F : Ab (Gal L) →* ℂˣ,
    (∀ g, F (toAb g) = χ g) → F y = F y') : y = y' := by
  by_contra hne
  obtain ⟨g, hg⟩ := toAb_surj (y⁻¹ * y')
  have hg1 : toAb g ≠ 1 := fun e => hne (inv_mul_eq_one.1 (hg.trans e))
  obtain ⟨V, N, hN, h1, h2, h3, h4⟩ := sep hg1
  let V' := V.subgroupOf (Gal L)
  have : V'.Normal := ⟨fun b hb a => by
    have := h3 a a.2 b b.2
    change (a : G) * b * (a : G)⁻¹ ∈ V
    simpa [mul_assoc] using V.mul_mem this hb⟩
  have : (Gal N).FiniteIndex := ⟨by rw [gal_index]; exact Module.finrank_pos.ne'⟩
  have : V'.FiniteIndex := Subgroup.finiteIndex_of_le (H := (Gal N).subgroupOf (Gal L))
    fun a ha => h2 ⟨a.2, ha⟩
  letI : CommGroup (Gal L ⧸ V') :=
    { (inferInstance : Group (Gal L ⧸ V')) with
      mul_comm := fun x z => by
        induction x using QuotientGroup.induction_on with | _ a =>
        induction z using QuotientGroup.induction_on with | _ b =>
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have := h3 b⁻¹ (inv_mem b.2) a⁻¹ (inv_mem a.2)
        change ((a * b : Gal L) : G)⁻¹ * (b * a : Gal L) ∈ V
        simpa [mul_assoc] using this }
  have hne1 : (QuotientGroup.mk g : Gal L ⧸ V') ≠ 1 := fun e => h4 ((QuotientGroup.eq_one_iff (N := V') g).1 e)
  obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Gal L ⧸ V') ℂ hne1
  let χ : Gal L →* ℂˣ := ψ.comp (QuotientGroup.mk' V')
  have hχ : HasFiniteLevel₃ χ := ⟨N, hN, fun a ha => by
    show ψ (QuotientGroup.mk a) = 1
    rw [(QuotientGroup.eq_one_iff (N := V') a).2 (h2 ⟨a.2, ha⟩)]; exact map_one ψ⟩
  obtain ⟨F, -, hF⟩ := ab_lift χ hχ.cont
  have := h χ hχ F hF
  apply hψ
  have e2 : F (toAb g) = 1 := by rw [← hg, map_mul, map_inv, this, inv_mul_cancel]
  rw [hF] at e2
  exact e2
theorem transfer_involution_eq_one_of_not_mem {k L : Fld} {C : Type} [CommGroup C] (hn : ∀ g ∈ Gal k, ∀ n ∈ Gal L, g * n * g⁻¹ ∈ Gal L)
    [((Gal L).subgroupOf (Gal k)).FiniteIndex] (χ' : (Gal L).subgroupOf (Gal k) →* C) (c : Gal k)
    (hc : c * c = 1) (hcL : (c : G) ∉ Gal L) : χ'.transfer c = 1 := by
  let := ((Gal L).subgroupOf (Gal k)).fintypeQuotientOfFiniteIndex
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  refine Finset.prod_eq_one fun q _ => ?_
  have hp : Function.IsPeriodicPt (fun x => c • x) 2 q.out := by
    change (fun x => c • x)^[2] q.out = q.out
    simp [← mul_smul, hc]
  have hm2 : Function.minimalPeriod (fun x => c • x) q.out ∣ 2 := hp.minimalPeriod_dvd
  have hm0 : 0 < Function.minimalPeriod (fun x => c • x) q.out := hp.minimalPeriod_pos two_pos
  rcases (Nat.dvd_prime Nat.prime_two).1 hm2 with e | e
  · exfalso
    have hf : Function.IsFixedPt (fun x => c • x) q.out := Function.minimalPeriod_eq_one_iff_isFixedPt.1 e
    have h1 : c • (q.out.out : Gal k ⧸ (Gal L).subgroupOf (Gal k)) = q.out.out := by
      rw [QuotientGroup.out_eq']; exact hf
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf] at h1
    apply hcL
    set y : Gal k := q.out.out
    have h2 := hn (y : G) y.2 _ h1
    have h3 : (y : G) * ((c * y)⁻¹ * y : Gal k) * (y : G)⁻¹ = (c : G)⁻¹ := by simp [mul_assoc]
    rw [h3] at h2
    simpa using inv_mem h2
  · convert map_one χ'
    ext
    simp [e, pow_two, hc]
end IdelicGaloisModules
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter IdelicClassFields.D
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace IdelicGaloisModules
variable {k L : Fld} [NumberField k] [NumberField L] (h : k ≤ L)
lemma ideleInclusion_infinitePart_eq_one (hL : IsEmpty {w : InfinitePlace L // w.IsReal}) (x) : ioR h ((x, 1) : IdeleGroup₂ k) = 1 :=
  idele_ext₂ (Prod.ext (funext fun w => hL.elim w) rfl) fun u => by
    rw [finiteComponent_ideleInclusion, ideleComponent_ideleInclusion (liesOver_placeUnder _ u) (liesOver_placeUnder _ u).ex.choose_spec, ideleComponent_infinite_eq_one, map_one, map_one]
lemma conj_not (hL : IsEmpty {w : InfinitePlace L // w.IsReal}) {v : InfinitePlace k} {c : G}
    (hc : IsConjAt k v c) : c ∉ Gal L := fun hcL => by
  obtain ⟨φ, -, hφ⟩ := hc
  have : ComplexEmbedding.IsReal (φ.comp (algebraMap L Qb)) := by
    rw [ComplexEmbedding.isReal_iff]
    ext z
    rw [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply, ← hφ]
    exact congrArg φ (mem_Gal.1 hcL z z.2)
  exact hL.elim ⟨_, InfinitePlace.isReal_mk_iff.2 this⟩
omit [NumberField k] [NumberField L] in
lemma ex_conj (w : InfinitePlace k) : ∃ c, IsConjAt k w c := by
  obtain ⟨φ, h⟩ := TB9.exists_ext k w.embedding
  obtain ⟨σ, hc⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
    (ComplexEmbedding.conjugate φ) (Subsingleton.elim _ _)
  exact ⟨σ.symm, φ, by rw [show φ.comp (algebraMap k Qb) = w.embedding from RingHom.ext h, w.mk_embedding],
    fun x => RingHom.congr_fun hc x⟩
omit [NumberField k] [NumberField L] in
lemma conj_mem {w : InfinitePlace k} (hw : w.IsReal) {c} (h : IsConjAt k w c) : c ∈ Gal k := by
  obtain ⟨φ, rfl, h⟩ := h
  refine mem_Gal.2 fun x hx => φ.injective ((h x).trans ?_)
  exact RingHom.congr_fun (InfinitePlace.isReal_mk_iff.1 hw) ⟨x, hx⟩
theorem hecke_transfer_eq_hecke_ideleInclusion (hL : IsEmpty {w : InfinitePlace L // w.IsReal}) (hn : ∀ g ∈ Gal k, ∀ n ∈ Gal L, g * n * g⁻¹ ∈ Gal L)
    [((Gal L).subgroupOf (Gal k)).FiniteIndex] {χ : Gal L →* ℂˣ} (hχ : HasFiniteLevel₃ χ)
    (χ' : (Gal L).subgroupOf (Gal k) →* ℂˣ)
    (e' : ∀ (g : (Gal L).subgroupOf (Gal k)) (g' : Gal L), ((g : Gal k) : G) = g' → χ' g = χ g') (a : IdeleGroup₂ k) :
    hecke k (MonoidHom.transfer χ') a = hecke L χ (ioR h a) := by
  have hc' := IdelicClassFields.classFieldTheoryStatements_holds
  obtain ⟨N₀, fd0, h1⟩ := hχ
  have fdL : FiniteDimensional ℚ L := inferInstance
  obtain ⟨N, _, _, n1, n2⟩ := exists_normal_gal_le_gal_both fd0 fdL
  have t1 := transfer_eq_one_of_trivial_on_normal (M := Gal N) (χ' := χ') fun g hg => (e' g ⟨_, g.2⟩ rfl).trans (h1 _ (n1 hg))
  have hV : HasFiniteLevel₃ (MonoidHom.transfer χ') := ⟨N, inferInstance, t1⟩
  have hχ : HasFiniteLevel₃ χ := ⟨N₀, fd0, h1⟩
  let Z := (hecke k (MonoidHom.transfer χ') / (hecke L χ).comp (ioR h)).ker
  have ho : IsOpen (Z : Set (IdeleGroup₂ k)) := by
    refine Subgroup.isOpen_mono (H₁ := _ ⊓ _) (fun a ha => ?_) ((hV.hk hc').1.inter (isOpen_ker_comp_ideleInclusion h IdelicClassFields.openSub
      (hχ.hk hc').1 fun w => Subgroup.isOpen_mono inf_le_left (open_ker (lc_cont hc' (ptV L w) hχ))))
    exact div_eq_one.2 (Eq.trans ha.1 (Eq.symm ha.2))
  have hZ := (IdelicClassFields.openSub k Z ho).2.2.2 a (fun v => ?_) (fun v => ?_)
  · exact div_eq_one.1 (MonoidHom.mem_ker.1 hZ)
  · obtain ⟨b, hb⟩ := ex_up h v (evI v a)
    refine div_eq_one.2 ?_
    rw [MonoidHom.comp_apply, ideleInclusion_singleIdele_eq_prod h v _ b hb, map_prod]
    exact IdelicClassFields.globVer hc' IdelicClassFields.wa IdelicClassFields.openSub k L h N₀ fd0 χ χ' h1 e' v _ b hb
  · refine div_eq_one.2 ?_
    rw [MonoidHom.comp_apply, show atR v (a.1.1 v) = ((Pi.mulSingle v (a.1.1 v), 1), 1) from rfl,
      ideleInclusion_infinitePart_eq_one h hL, map_one]
    obtain ⟨c0, hc0⟩ := ex_conj v.1
    let c : Gal k := ⟨c0, conj_mem v.2 hc0⟩
    have hc : IsConjAt k v.1 c := hc0
    rcases lt_or_gt_of_ne (Units.ne_zero (a.1.1 v)) with hneg | hpos
    · rw [((hecke_inf hc'.gr k hV.cont).1 v _).2 hneg c hc]
      exact transfer_involution_eq_one_of_not_mem hn χ' c (Subtype.ext (F.conj_sq hc)) (conj_not hL hc)
    · exact ((hecke_inf hc'.gr k hV.cont).1 v _).1 hpos
end IdelicGaloisModules
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace TransferComparison
variable {Γ H : Type} [Group Γ] [Group H] (p : H →* Γ) (S : Subgroup H)
def pq : S ⧸ p.ker.subgroupOf S → Γ := fun q => Quotient.liftOn' q (fun s : S => p s) (by
  intro a b h
  have h1 := QuotientGroup.leftRel_apply.mp h
  have h2 : p ((a : H)⁻¹ * b) = 1 := by
    simpa [Subgroup.mem_subgroupOf, MonoidHom.mem_ker] using h1
  rw [map_mul, map_inv, inv_mul_eq_one] at h2
  exact h2)
theorem kerCosetMap_mk (s : S) : pq p S (s : S ⧸ p.ker.subgroupOf S) = p s := rfl
theorem kerCosetMap_injective : Function.Injective (pq p S) := by
  intro q q' h
  induction q using QuotientGroup.induction_on with | _ a =>
  induction q' using QuotientGroup.induction_on with | _ b =>
  rw [kerCosetMap_mk, kerCosetMap_mk] at h
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
  simp [h]
theorem kerCosetMap_smul (g : S) (q : S ⧸ p.ker.subgroupOf S) : pq p S (g • q) = p g * pq p S q := by
  induction q using QuotientGroup.induction_on with | _ a =>
  show pq p S ((g * a : S) : S ⧸ p.ker.subgroupOf S) = _
  rw [kerCosetMap_mk, kerCosetMap_mk]; simp
theorem kerCosetMap_mem_map (q : S ⧸ p.ker.subgroupOf S) : pq p S q ∈ S.map p := by
  induction q using QuotientGroup.induction_on with | _ a =>
  exact ⟨a, a.2, rfl⟩
end TransferComparison
open TransferComparison in
theorem verLem : T.TransferComparison := by
  intro Γ H _ _ _ p J A _ _ r S χ χ' _ hχ g x hv
  obtain ⟨t, ht, hx⟩ := hv
  have hm : ∀ q, (pq p S q)⁻¹ ∈ S.map p := fun q => inv_mem (kerCosetMap_mem_map p S q)
  let f : S ⧸ p.ker.subgroupOf S → S := fun q => ⟨(t (pq p S q)⁻¹)⁻¹, inv_mem (ht _ (hm q)).1⟩
  have hf : ∀ q, ((f q : S) : S ⧸ p.ker.subgroupOf S) = q := fun q => by
    apply kerCosetMap_injective p S
    rw [kerCosetMap_mk]
    simp [f, (ht _ (hm q)).2]
  let Tr : (p.ker.subgroupOf S).LeftTransversal := ⟨Set.range f, Subgroup.isComplement_range_left hf⟩
  have key : ∀ q, (Tr.2.leftQuotientEquiv q : S) = f q :=
    fun q => Subgroup.IsComplement.leftQuotientEquiv_apply hf q
  rw [MonoidHom.transfer_def χ' Tr g]
  let := (p.ker.subgroupOf S).fintypeQuotientOfFiniteIndex
  show _ = ∏ q, _
  rw [hx, ofAdd_sum, map_prod]
  symm
  refine Finset.prod_nbij (fun q => (pq p S q)⁻¹) ?_ ?_ ?_ ?_
  · intro q _
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm q⟩)
  · intro q _ q' _ h
    exact kerCosetMap_injective p S (inv_injective h)
  · intro γ hγ
    have hγ' : γ ∈ S.map p := by simpa using hγ
    obtain ⟨s, hs, rfl⟩ := hγ'
    refine ⟨((⟨s, hs⟩⁻¹ : S) : S ⧸ p.ker.subgroupOf S), by simp, ?_⟩
    show (pq p S _)⁻¹ = _
    rw [kerCosetMap_mk]; simp
  · intro q _
    rw [hχ]
    congr 3
    simp only [Subgroup.smul_apply_eq_smul_apply_inv_smul, key, f, kerCosetMap_smul]
    simp [mul_assoc]
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter IdelicClassFields.D
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace IdelicGaloisModules
variable {l : ℕ} {E : Dat l} (O : Obj E) (S : Subgroup (Gal E.F))
lemma ex_fld (hS : E.p.ker ≤ S) : ∃ E' : Fld, FiniteDimensional ℚ E' ∧ Gal E' = S.map (Gal E.F).subtype :=
  fld_of_sub _ E.fd fun g hg => ⟨⟨g, gal_extensionField_le_gal_baseField hg⟩, hS (E.p_one.2 hg), rfl⟩
variable {S} {E' : Fld} (hE' : Gal E' = S.map (Gal E.F).subtype)
include hE'
lemma coe_mem_gal_iff_mem_subgroup (g : Gal E.F) : (g : G) ∈ Gal E' ↔ g ∈ S := by
  rw [hE']
  exact ⟨fun ⟨g', h1, h2⟩ => (Subtype.ext h2 : g' = g) ▸ h1, fun h => ⟨g, h, rfl⟩⟩
lemma gal_intermediate_le_gal_baseField : Gal E' ≤ Gal E.F := by rw [hE']; exact Subgroup.map_subtype_le _
lemma gal_extensionField_le_gal_intermediate (hS : E.p.ker ≤ S) : Gal E.K ≤ Gal E' := fun g hg =>
  (coe_mem_gal_iff_mem_subgroup hE' ⟨g, gal_extensionField_le_gal_baseField hg⟩).2 (hS (E.p_one.2 hg))
lemma le_K (hS : E.p.ker ≤ S) : E' ≤ E.K := fun z hz =>
  mem_of_fixed fun g hg => mem_Gal.1 (gal_extensionField_le_gal_intermediate hE' hS hg) z hz
lemma nrm (g) (hg : g ∈ Gal E') (n) (hn : n ∈ Gal E.K) : g * n * g⁻¹ ∈ Gal E.K :=
  E.gal.2 g (gal_intermediate_le_gal_baseField hE' hg) n hn
def eS : S ≃* Gal E' where
  toFun x := ⟨x.1.1, (coe_mem_gal_iff_mem_subgroup hE' x.1).2 x.2⟩
  invFun y := ⟨⟨y.1, gal_intermediate_le_gal_baseField hE' y.2⟩, (coe_mem_gal_iff_mem_subgroup hE' _).1 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
lemma fi2 (hS : E.p.ker ≤ S) : ((Gal E.K).subgroupOf (Gal E')).FiniteIndex := by
  have : (Gal E.K).FiniteIndex := ⟨by rw [gal_index]; exact Module.finrank_pos.ne'⟩
  infer_instance
omit hE' in
lemma finiteLevel_transfer {k L : Fld} (hL : FiniteDimensional ℚ L) [((Gal L).subgroupOf (Gal k)).FiniteIndex] {χ : Gal L →* ℂˣ} (hχ : HasFiniteLevel₃ χ)
    (χ' : (Gal L).subgroupOf (Gal k) →* ℂˣ)
    (e' : ∀ (g : (Gal L).subgroupOf (Gal k)) (g' : Gal L), ((g : Gal k) : G) = g' → χ' g = χ g') :
    HasFiniteLevel₃ (MonoidHom.transfer χ') := by
  obtain ⟨N₀, fd0, h1⟩ := hχ
  obtain ⟨N, _, _, n1, n2⟩ := exists_normal_gal_le_gal_both fd0 hL
  exact ⟨N, inferInstance, transfer_eq_one_of_trivial_on_normal (M := Gal N) (χ' := χ') fun g hg => (e' g ⟨_, g.2⟩ rfl).trans (h1 _ (n1 hg))⟩
theorem key [NumberField E'] (hS : E.p.ker ≤ S) (g : S) (x : ActionModule O.aX) (hv : IsTransferImage E.p O.r S g x) (a : IdeleGroup₂ E')
    (ha : globalArtinMap E' a = toAb (eS hE' g)) : x.val = globalArtinMap E.K (ioR (le_K hE' hS) a) := by
  have := fi2 hE' hS
  apply ab_sep
  intro χ hχ F hF
  let χJ : Multiplicative (ActionModule O.aX) →* ℂˣ :=
    { toFun := fun m => F (ActionModule.val (Multiplicative.toAdd m))
      map_one' := by simp [ActionModule.val_zero]
      map_mul' := fun m n => by simp [ActionModule.val_add] }
  let χ' : E.p.ker.subgroupOf S →* ℂˣ := χ.comp
    { toFun := fun n => ⟨n.1.1, E.p_one.1 n.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let χ'' : (Gal E.K).subgroupOf (Gal E') →* ℂˣ := χ.comp
    { toFun := fun n => ⟨n.1.1, n.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have h1 : χJ (Multiplicative.ofAdd x) = MonoidHom.transfer χ' g := by
    refine verLem _ _ E.p _ _ O.r S χJ χ' (fun n => ?_) g x hv
    have hK : ((n.1.1 : Gal E.F) : G) ∈ Gal E.K := E.p_one.1 n.2
    change χ _ = F (ActionModule.val (O.r n.1.1))
    simp only [Obj.r, dif_pos hK, ActionModule.val_mk, hF]
    rfl
  have h2 : MonoidHom.transfer χ'' (eS hE' g) = MonoidHom.transfer χ' g :=
    transfer_equiv (eS hE') (fun a => by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, MonoidHom.mem_ker, E.p_one]; rfl) χ' χ''
      (fun _ _ => rfl) g
  have e'' : ∀ (g : (Gal E.K).subgroupOf (Gal E')) (g' : Gal E.K), ((g : Gal E') : G) = g' → χ'' g = χ g' :=
    fun g g' e => congrArg χ (Subtype.ext e)
  have hV := finiteLevel_transfer E.fd hχ χ'' e''
  have h3 := hecke_spec hV.cont a _ ha
  rw [hecke_transfer_eq_hecke_ideleInclusion (le_K hE' hS) (noReal E) (nrm hE') hχ χ'' e'' a] at h3
  obtain ⟨F', -, hF', h4⟩ := hecke_lift hχ.cont
  have hFF : F = F' := MonoidHom.ext fun y => by
    obtain ⟨g, rfl⟩ := toAb_surj y; rw [hF, hF']
  rw [h4, ← hFF, h2, ← h1, inv_inj] at h3
  exact h3.symm
end IdelicGaloisModules
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace ProjectiveDimensionLeOneAt
variable {l : ℕ} (E : Dat l)
section abs
variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
theorem placeLiesOver_comp {c : K →+* L} {d : L →+* M} {v : HeightOneSpectrum (𝓞 K)}
    {w : HeightOneSpectrum (𝓞 L)} {u : HeightOneSpectrum (𝓞 M)} (h : Ov c v w) (h' : Ov d w u) :
    Ov (d.comp c) v u := by
  rw [WeilGroupLocal.F.Ov, ← h, ← h', Ideal.comap_comap]
  rfl
theorem finiteIdeleMap_comp (c : K →+* L) (d : L →+* M) (a : IdeleGroup₂ K) : io (d.comp c) a = io d (io c a) := by
  refine idele_ext₂ (by rw [ideleInclusion_fst, ideleInclusion_fst]) fun u => ?_
  obtain ⟨f, hf⟩ := (liesOver_placeUnder c (und d u)).ex
  obtain ⟨f', hf'⟩ := (liesOver_placeUnder d u).ex
  rw [ideleComponent_ideleInclusion (placeLiesOver_comp (liesOver_placeUnder c (und d u)) (liesOver_placeUnder d u)) (hf'.comp hf), ideleComponent_ideleInclusion (liesOver_placeUnder d u) hf',
    ideleComponent_ideleInclusion (liesOver_placeUnder c _) hf]
  rfl
theorem finiteIdeleMap_id (a : IdeleGroup₂ K) : io (RingHom.id K) a = (1, a.2) := by
  refine idele_ext₂ (ideleInclusion_fst _) fun u => ?_
  have o : Ov (RingHom.id K) u u := by
    exact Ideal.comap_id _
  rw [ideleComponent_ideleInclusion o (f := RingHom.id _) ⟨continuous_id, fun _ => rfl⟩]
  rfl
theorem finiteIdeleMap_finitePart (c : K →+* L) (a : IdeleGroup₂ K) : io c (1, a.2) = io c a := by
  refine idele_ext₂ (by rw [ideleInclusion_fst, ideleInclusion_fst]) fun u => ?_
  obtain ⟨f, hf⟩ := (liesOver_placeUnder c u).ex
  rw [ideleComponent_ideleInclusion (liesOver_placeUnder c u) hf, ideleComponent_ideleInclusion (liesOver_placeUnder c u) hf]
  rfl
theorem unitsMap_mem_localUnits {c : K →+* L} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    {f : AdicCompletionAt v →+* AdicCompletionAt w} (hf : IsCompletionExtension c f) (h : Ov c v w) {a : (AdicCompletionAt v)ˣ} (ha : a ∈ LocalUnitGroup v) :
    un f a ∈ LocalUnitGroup w := by
  obtain ⟨e, -, he⟩ := hf.val h
  rw [mem_localUnitGroup_iff_valued] at ha ⊢
  change Valued.v (f a) = 1
  rw [he, ha, one_pow]
end abs
theorem ovS (σ : E.Γ) (w : IdelicClassFields.Pl E.K) : Ov σ.1.toRingHom w (σ • w) := by
  change ((w.asIdeal.comap (RingOfIntegers.mapRingHom (σ⁻¹).1.toRingHom)).comap
    (RingOfIntegers.mapRingHom σ.1.toRingHom)) = _
  rw [Ideal.comap_comap]
  have : (RingOfIntegers.mapRingHom (σ⁻¹).1.toRingHom).comp
      (RingOfIntegers.mapRingHom σ.1.toRingHom) = RingHom.id _ := by
    have : (σ⁻¹ * σ).1 = 1 := by simp
    exact RingHom.ext fun x => RingOfIntegers.ext (congrArg (fun τ : RingAut E.K => τ (x : E.K)) this)
  rw [this, Ideal.comap_id]
def finiteIdeleGaloisMap (σ : E.Γ) (a : E.FiniteIdeles) : E.FiniteIdeles := (io σ.1.toRingHom (1, a)).2
theorem finiteIdeleGaloisMap_eq_finiteIdeleMap (σ : E.Γ) (a : E.FiniteIdeles) : ((1, finiteIdeleGaloisMap E σ a) : IdeleGroup₂ E.K) = io σ.1.toRingHom (1, a) :=
  Prod.ext (ideleInclusion_fst _).symm rfl
theorem finiteIdeleGaloisMap_mul (σ τ : E.Γ) (a : E.FiniteIdeles) : finiteIdeleGaloisMap E (σ * τ) a = finiteIdeleGaloisMap E σ (finiteIdeleGaloisMap E τ a) := by
  rw [finiteIdeleGaloisMap, finiteIdeleGaloisMap, finiteIdeleGaloisMap_eq_finiteIdeleMap, ← finiteIdeleMap_comp]
  rfl
theorem finiteIdeleGaloisMap_one (a : E.FiniteIdeles) : finiteIdeleGaloisMap E 1 a = a := by
  rw [finiteIdeleGaloisMap]
  exact congrArg Prod.snd (finiteIdeleMap_id (1, a))
def aJ : E.Γ →* MulAut E.FiniteIdeles := MonoidHom.mk' (fun σ =>
  { toFun := finiteIdeleGaloisMap E σ
    invFun := finiteIdeleGaloisMap E σ⁻¹
    left_inv := fun a => by rw [← finiteIdeleGaloisMap_mul, inv_mul_cancel, finiteIdeleGaloisMap_one]
    right_inv := fun a => by rw [← finiteIdeleGaloisMap_mul, mul_inv_cancel, finiteIdeleGaloisMap_one]
    map_mul' := fun a b => by
      have : ((1, a * b) : IdeleGroup₂ E.K) = (1, a) * (1, b) := by simp
      rw [finiteIdeleGaloisMap, this, map_mul]; rfl }) fun σ τ => MulEquiv.ext fun a => finiteIdeleGaloisMap_mul E σ τ a
theorem finiteComponent_finiteIdeleGaloisMap (σ : E.Γ) (w : IdelicClassFields.Pl E.K) {f : AdicCompletionAt w →+* AdicCompletionAt (σ • w)} (hf : IsCompletionExtension σ.1.toRingHom f)
    (a : E.FiniteIdeles) : evI (σ • w) (1, finiteIdeleGaloisMap E σ a) = un f (evI w (1, a)) := by
  rw [finiteIdeleGaloisMap_eq_finiteIdeleMap]
  exact ideleComponent_ideleInclusion (ovS E σ w) hf _
theorem exists_continuous_conj_abelianization (h : Gal E.F) : ∃ C : Ab (Gal E.K) →* Ab (Gal E.K), Continuous C ∧
    ∀ (g g' : Gal E.K), (g' : G) = h * g * (h : G)⁻¹ → C (toAb g) = toAb g' :=
  exists_topAbelianization_conj_hom (h : G) fun g hg => E.gal.2 h h.2 g hg
def cj (h : Gal E.F) : Ab (Gal E.K) →* Ab (Gal E.K) := (exists_continuous_conj_abelianization E h).choose
theorem continuous_abelianizationConj (h : Gal E.F) : Continuous (cj E h) := (exists_continuous_conj_abelianization E h).choose_spec.1
theorem abelianizationConj_toAb (h : Gal E.F) (g g' : Gal E.K) (e : (g' : G) = h * g * (h : G)⁻¹) :
    cj E h (toAb g) = toAb g' := (exists_continuous_conj_abelianization E h).choose_spec.2 g g' e
theorem abelianizationConj_mul (h h' : Gal E.F) : cj E (h * h') = (cj E h).comp (cj E h') := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨g, rfl⟩ := toAb_surj x
  let g₁ : Gal E.K := ⟨h' * g * (h' : G)⁻¹, E.gal.2 h' h'.2 g g.2⟩
  let g₂ : Gal E.K := ⟨h * g₁ * (h : G)⁻¹, E.gal.2 h h.2 g₁ g₁.2⟩
  rw [MonoidHom.comp_apply, abelianizationConj_toAb E h' g g₁ rfl, abelianizationConj_toAb E h g₁ g₂ rfl,
    abelianizationConj_toAb E (h * h') g g₂ (by simp [g₁, g₂, mul_assoc])]
theorem abelianizationConj_eq_id_of_mem_ker {m : Gal E.F} (hm : E.p m = 1) : cj E m = MonoidHom.id _ := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨g, rfl⟩ := toAb_surj x
  have hm' := E.p_one.1 hm
  let M : Gal E.K := ⟨m, hm'⟩
  let g' : Gal E.K := ⟨m * g * (m : G)⁻¹, E.gal.2 m m.2 g g.2⟩
  rw [abelianizationConj_toAb E m g g' rfl]
  have : g' = M * g * M⁻¹ := rfl
  change (QuotientGroup.mk g' : Ab (Gal E.K)) = QuotientGroup.mk g
  rw [this, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_comm, inv_mul_cancel_left]
theorem abelianizationConj_congr {h h' : Gal E.F} (e : E.p h = E.p h') : cj E h = cj E h' := by
  have : E.p (h⁻¹ * h') = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
  have h2 : h' = h * (h⁻¹ * h') := by group
  rw [h2, abelianizationConj_mul, abelianizationConj_eq_id_of_mem_ker E this]
  rfl
def sec (γ : E.Γ) : Gal E.F := (E.p_surj γ).choose
theorem p_sec (γ : E.Γ) : E.p (sec E γ) = γ := (E.p_surj γ).choose_spec
def aX : E.Γ →* MulAut (Ab (Gal E.K)) := MonoidHom.mk' (fun γ =>
  { toFun := cj E (sec E γ)
    invFun := cj E (sec E γ⁻¹)
    left_inv := fun a => by
      have : cj E (sec E γ⁻¹ * sec E γ) = MonoidHom.id _ :=
        abelianizationConj_eq_id_of_mem_ker E (by rw [map_mul, p_sec, p_sec, inv_mul_cancel])
      rw [abelianizationConj_mul] at this
      exact DFunLike.congr_fun this a
    right_inv := fun a => by
      have : cj E (sec E γ * sec E γ⁻¹) = MonoidHom.id _ :=
        abelianizationConj_eq_id_of_mem_ker E (by rw [map_mul, p_sec, p_sec, mul_inv_cancel])
      rw [abelianizationConj_mul] at this
      exact DFunLike.congr_fun this a
    map_mul' := map_mul _ }) fun γ δ => MulEquiv.ext fun a => by
  have : cj E (sec E (γ * δ)) = cj E (sec E γ * sec E δ) :=
    abelianizationConj_congr E (by rw [map_mul, p_sec, p_sec, p_sec])
  rw [abelianizationConj_mul] at this
  exact DFunLike.congr_fun this a
theorem abelianizationAction_apply (h : Gal E.F) (x) : aX E (E.p h) x = cj E h x :=
  DFunLike.congr_fun (abelianizationConj_congr E (p_sec E (E.p h))) x
end ProjectiveDimensionLeOneAt
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace ProjectiveDimensionLeOneAt
variable {l : ℕ} (E : Dat l)
theorem phi_loc (h : Gal E.F) (w : IdelicClassFields.Pl E.K) {f : AdicCompletionAt w →+* AdicCompletionAt (E.p h • w)}
    (hf : IsCompletionExtension (E.p h).1.toRingHom f) (b : (AdicCompletionAt w)ˣ) :
    globalArtinMap E.K (atI (E.p h • w) (un f b)) = cj E h (globalArtinMap E.K (atI w b)) := by
  let y : Pt := ptV E.K (E.p h • w)
  let P' : Ideal AlgebraicIntegers₂ := ((h : G)⁻¹) • y.P
  have hm : P'.IsMaximal := WeilGroupLocal.A.max_smul y.max _
  let z : Pt := ptP E.K E.fd P' hm
  have hP : y.P = (h : G) • z.P := (smul_inv_smul (h : G) y.P).symm
  have hres : ∀ a : z.k, (((E.p h).1 a : E.K) : Qb) = (h : G) a := fun a => E.p_val h a
  have o1 : Ov (E.p h).1.toRingHom z.v y.v := liesOver_of_smul_prime _ (h : G) hres hP
  have hv : z.v = w := (placeUnder_eq_of_liesOver o1).symm.trans (placeUnder_eq_of_liesOver (ovS E (E.p h) w))
  let x : Pt := ⟨E.K, E.fd, w, P', hm, by rw [← hv]; rfl⟩
  obtain ⟨F, t⟩ := exists_completion_transport (x := x) (x' := y) (σ := (E.p h).1) (s := (h : G)) hres hP
  obtain ⟨g, hg⟩ := toAb_surj (localArtinMap x b)
  have hD : (h : G) * g * (h : G)⁻¹ ∈ y.D := t.D.2 (by simpa [mul_assoc] using g.2)
  have h2 := t.phi IdelicClassFields.classFieldTheoryStatements_holds.lr b g ⟨_, hD⟩ rfl hg
  have e3 : un f b = un F.toRingHom b := congrArg (fun φ => un φ b) (hf.uniq t.ex)
  have e1 := (globalArtinMap_spec IdelicClassFields.classFieldTheoryStatements_holds.gr E.K).2.1 w P' hm x.ov b _ g (isLocalIdeleAt_localIdele w b) hg
  have e2 := (globalArtinMap_spec IdelicClassFields.classFieldTheoryStatements_holds.gr E.K).2.1 (E.p h • w) y.P y.max y.ov _ _ ⟨_, hD⟩ (isLocalIdeleAt_localIdele _ _) h2
  calc globalArtinMap E.K (atI (E.p h • w) (un f b)) = toAb _ :=
        (congrArg (fun q => globalArtinMap E.K (atI (E.p h • w) q)) e3).trans e2
    _ = cj E h (toAb ⟨g, g.2.2⟩) := (abelianizationConj_toAb E h _ _ rfl).symm
    _ = _ := by rw [e1]
theorem phi_eq (h : Gal E.F) (a : E.FiniteIdeles) :
    globalArtinMap E.K (1, finiteIdeleGaloisMap E (E.p h) a) = cj E h (globalArtinMap E.K (1, a)) := by
  have c0 := (globalArtinMap_spec IdelicClassFields.classFieldTheoryStatements_holds.gr E.K).1
  have A : Tendsto (fun S : Finset (IdelicClassFields.Pl E.K) => cj E h (globalArtinMap E.K (∏ v ∈ S, atI v (evI v (1, a)))))
      atTop (𝓝 (cj E h (globalArtinMap E.K (1, a)))) :=
    ((continuous_abelianizationConj E h).tendsto _).comp ((c0.tendsto _).comp (tends_prod (1, a)))
  have I : Tendsto (fun S : Finset (IdelicClassFields.Pl E.K) => S.image (fun v => E.p h • v)) atTop atTop :=
    tendsto_finset_image_atTop_atTop (i := fun v => (E.p h)⁻¹ • v) fun v => smul_inv_smul _ v
  have B : Tendsto (fun S : Finset (IdelicClassFields.Pl E.K) => globalArtinMap E.K (∏ w ∈ S.image (fun v => E.p h • v),
      atI w (evI w (1, finiteIdeleGaloisMap E (E.p h) a)))) atTop (𝓝 (globalArtinMap E.K (1, finiteIdeleGaloisMap E (E.p h) a))) :=
    ((c0.tendsto _).comp (tends_prod (1, finiteIdeleGaloisMap E (E.p h) a))).comp I
  refine tendsto_nhds_unique B (A.congr fun S => ?_)
  rw [map_prod, map_prod, Finset.prod_image fun _ _ _ _ e => MulAction.injective _ e, map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  obtain ⟨f, hf⟩ := (ovS E (E.p h) v).ex
  rw [finiteComponent_finiteIdeleGaloisMap E _ v hf a, phi_loc E h v hf]
theorem finiteIdeleGaloisMap_principalIdele (σ : E.Γ) (a : E.Kˣ) : finiteIdeleGaloisMap E σ (principalIdele₃ E.K a).2 = (principalIdele₃ E.K (E.aK σ a)).2 := by
  have : ((1, finiteIdeleGaloisMap E σ (principalIdele₃ E.K a).2) : IdeleGroup₂ E.K) = (1, (principalIdele₃ E.K (E.aK σ a)).2) := by
    rw [finiteIdeleGaloisMap_eq_finiteIdeleMap, finiteIdeleMap_finitePart]
    refine idele_ext₂ (by rw [ideleInclusion_fst]) fun w => ?_
    exact ideleInclusion_principalIdele a w
  exact (Prod.mk.inj this).2
def Φ : ActionModule (aJ E) →ₗ[IntGroupRing E.Γ] ActionModule (aX E) :=
  mkLin (AddMonoidHom.mk' (fun a => ActionModule.mk _ (globalArtinMap E.K (1, a.val))) fun a b => ActionModule.ext (by
    have : ((1, (a + b).val) : IdeleGroup₂ E.K) = (1, a.val) * (1, b.val) := by
      simp [ActionModule.val_add]
    rw [ActionModule.val_mk, this, map_mul]; rfl)) fun g a => ActionModule.ext (by
    obtain ⟨h, rfl⟩ := E.p_surj g
    show globalArtinMap E.K (1, (o (E.p h) • a).val) = _
    rw [ActionModule.val_smul, ActionModule.val_smul]
    exact (phi_eq E h a.val).trans (abelianizationAction_apply E h _).symm)
def κ : ActionModule E.aK →ₗ[IntGroupRing E.Γ] ActionModule (aJ E) :=
  mkLin (AddMonoidHom.mk' (fun a => ActionModule.mk _ (principalIdele₃ E.K a.val).2) fun a b => ActionModule.ext (by
    rw [ActionModule.val_mk, ActionModule.val_add, map_mul]; rfl)) fun g a => ActionModule.ext (by
    show (principalIdele₃ E.K (o g • a).val).2 = _
    rw [ActionModule.val_smul, ActionModule.val_smul]
    exact (finiteIdeleGaloisMap_principalIdele E g a.val).symm)
def pr (w : IdelicClassFields.Pl E.K) : ActionModule (aJ E) →+ ActionModule (aJ E) :=
  AddMonoidHom.mk' (fun a => ActionModule.mk _ (atI w (evI w (1, a.val))).2) fun a b => ActionModule.ext (by
    have : ((1, (a + b).val) : IdeleGroup₂ E.K) = (1, a.val) * (1, b.val) := by
      simp [ActionModule.val_add]
    rw [ActionModule.val_mk, this, map_mul, map_mul]; rfl)
def U : Submodule (IntGroupRing E.Γ) (ActionModule (aJ E)) := mkSub
  { carrier := {a | ∀ w, (∀ P (γ : E.Γ), γ • E.y P ≠ w) → evI w (1, a.val) ∈ LocalUnitGroup w}
    add_mem' := fun {a b} ha hb w hw => by
      have : ((1, (a + b).val) : IdeleGroup₂ E.K) = (1, a.val) * (1, b.val) := by
        simp [ActionModule.val_add]
      rw [this, map_mul]
      exact mul_mem (ha w hw) (hb w hw)
    zero_mem' := fun w _ => by
      have : ((1, (0 : ActionModule (aJ E)).val) : IdeleGroup₂ E.K) = 1 := rfl
      rw [this, map_one]
      exact one_mem _
    neg_mem' := fun {a} ha w hw => by
      have : ((1, (-a).val) : IdeleGroup₂ E.K) = (1, a.val)⁻¹ := by
        simp [ActionModule.val_neg]
      rw [this, map_inv]
      exact inv_mem (ha w hw) } fun g a ha w hw => by
  obtain ⟨f, hf⟩ := (ovS E g (g⁻¹ • w)).ex
  have e : g • g⁻¹ • w = w := smul_inv_smul g w
  rw [ActionModule.val_smul]
  have h1 := finiteComponent_finiteIdeleGaloisMap E g (g⁻¹ • w) hf a.val
  have h2 := unitsMap_mem_localUnits hf (ovS E g (g⁻¹ • w)) (ha (g⁻¹ • w) fun P γ e' => hw P (g * γ) (by
    rw [mul_smul, e', e]))
  rw [← h1] at h2
  revert h2
  generalize g • g⁻¹ • w = w' at e
  subst e
  exact id
end ProjectiveDimensionLeOneAt
theorem objEx : T.ObjEx := fun _ E =>
  ⟨{  aJ := ProjectiveDimensionLeOneAt.aJ E
      haJ := fun σ a => ProjectiveDimensionLeOneAt.finiteIdeleGaloisMap_eq_finiteIdeleMap E σ a
      aX := ProjectiveDimensionLeOneAt.aX E
      haX := fun h n n' e => (ProjectiveDimensionLeOneAt.abelianizationAction_apply E h _).trans (ProjectiveDimensionLeOneAt.abelianizationConj_toAb E h n n' e)
      Φ := ProjectiveDimensionLeOneAt.Φ E
      hΦ := fun _ => rfl
      κ := ProjectiveDimensionLeOneAt.κ E
      hκ := fun _ => rfl
      pr := ProjectiveDimensionLeOneAt.pr E
      hpr := fun _ _ => rfl
      U := ProjectiveDimensionLeOneAt.U E
      hU := fun _ => Iff.rfl }⟩
namespace ProjectiveDimensionLeOneAt
theorem finiteComponent_finiteIdeleAction {l : ℕ} {E : Dat l} (O : Obj E) (σ : E.Γ) (w : IdelicClassFields.Pl E.K) {f : AdicCompletionAt w →+* AdicCompletionAt (σ • w)} (hf : IsCompletionExtension σ.1.toRingHom f)
    (a : E.FiniteIdeles) : evI (σ • w) (1, O.aJ σ a) = un f (evI w (1, a)) := by
  rw [O.haJ]
  exact ideleComponent_ideleInclusion (ovS E σ w) hf _
end ProjectiveDimensionLeOneAt
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace ProjectiveDimensionLeOneAt
variable {l : ℕ} {E : Dat l} (O : Obj E)
theorem idele_ext₄ {a b : ActionModule O.aJ} (h : ∀ w, evI w (1, a.val) = evI w (1, b.val)) : a = b :=
  ActionModule.ext (congrArg Prod.snd (idele_ext₂ (K := E.K) (a := (1, a.val)) (b := (1, b.val)) rfl h))
theorem one_at (w : IdelicClassFields.Pl E.K) (b) : ((1, (atI w b).2) : IdeleGroup₂ E.K) = atI w b :=
  Prod.ext (isLocalIdeleAt_localIdele w b).1.symm rfl
theorem finiteComponent_placeProjection_self (w : IdelicClassFields.Pl E.K) (a : ActionModule O.aJ) : evI w (1, (O.pr w a).val) = evI w (1, a.val) := by
  rw [O.hpr, one_at]; exact (isLocalIdeleAt_localIdele _ _).self
theorem finiteComponent_placeProjection_of_ne {w u : IdelicClassFields.Pl E.K} (h : u ≠ w) (a : ActionModule O.aJ) : evI u (1, (O.pr w a).val) = 1 := by
  rw [O.hpr, one_at]; exact (isLocalIdeleAt_localIdele _ _).ne h
theorem finiteComponent_actionModule_zero (u : IdelicClassFields.Pl E.K) : evI u (1, (0 : ActionModule O.aJ).val) = 1 := map_one _
theorem r_of (n : Gal E.F) (h : (n : G) ∈ Gal E.K) : O.r n = ActionModule.mk _ (toAb ⟨n, h⟩) := dif_pos h
theorem gal_le : Gal E.K ≤ Gal E.F := fun g hg => mem_Gal.2 fun a ha => mem_Gal.1 hg a (E.gal.1 ha)
variable (E) in
theorem tc : IsTotallyComplex E.K := by
  have hl := E.prime.two_le
  obtain ⟨ζ, hζ⟩ := IdelicClassFields.K.ex_prim (k := E.K) (n := l ^ 2) (by positivity) E.mu
  refine ⟨fun v => ?_⟩
  by_contra hv
  rw [InfinitePlace.not_isComplex_iff_isReal] at hv
  have hr : ComplexEmbedding.IsReal v.embedding := InfinitePlace.isReal_iff.1 hv
  have h1 := hζ.map_of_injective v.embedding.injective
  have hc : starRingEnd ℂ (v.embedding ζ) = v.embedding ζ := by
    have := RingHom.congr_fun hr ζ
    rwa [ComplexEmbedding.conjugate_coe_eq] at this
  have hn : ‖v.embedding ζ‖ = 1 := h1.norm'_eq_one (by positivity)
  have h2 : v.embedding ζ ^ 2 = 1 := by
    have := Complex.mul_conj (v.embedding ζ)
    rw [hc, Complex.normSq_eq_norm_sq, hn] at this
    simpa [sq] using this
  have := Nat.le_of_dvd two_pos (h1.dvd_of_pow_eq_one 2 h2)
  nlinarith
end ProjectiveDimensionLeOneAt
open ProjectiveDimensionLeOneAt
variable {l : ℕ}
theorem f_eqv (E : Dat l) (O : Obj E) : Eqv E.p ⊤ O.r := by
  refine ⟨fun n _ n' _ hn hn' => ?_, fun g _ n _ hn => ?_⟩
  · have h1 := E.p_one.1 hn
    have h2 := E.p_one.1 hn'
    rw [r_of O n h1, r_of O n' h2, r_of O (n * n') (mul_mem h1 h2)]
    rfl
  · have h1 := E.p_one.1 hn
    have h2 : ((g * n * g⁻¹ : Gal E.F) : G) ∈ Gal E.K := E.gal.2 g g.2 n h1
    rw [r_of O n h1, r_of O _ h2]
    refine ActionModule.ext ?_
    rw [ActionModule.val_smul, ActionModule.val_mk, ActionModule.val_mk]
    exact (O.haX g ⟨n, h1⟩ ⟨_, h2⟩ rfl).symm
theorem f_r_surj (E : Dat l) (O : Obj E) : ∀ x, ∃ n, E.p n = 1 ∧ O.r n = x := fun x => by
  obtain ⟨g, hg⟩ := toAb_surj x.val
  refine ⟨⟨g, gal_le g.2⟩, E.p_one.2 g.2, ?_⟩
  rw [r_of O _ g.2]
  exact ActionModule.ext hg.symm
theorem smul_placeProjection (E : Dat l) (O : Obj E) :
    ∀ (g : E.Γ) w a, o g • O.pr w a = O.pr (g • w) (o g • a) := fun g w a => idele_ext₄ O fun u => by
  obtain ⟨u', rfl⟩ : ∃ u', u = g • u' := ⟨g⁻¹ • u, (smul_inv_smul g u).symm⟩
  obtain ⟨f, hf⟩ := (ovS E g u').ex
  rw [ActionModule.val_smul, finiteComponent_finiteIdeleAction O g u' hf]
  by_cases h : u' = w
  · subst h
    rw [finiteComponent_placeProjection_self, finiteComponent_placeProjection_self, ActionModule.val_smul, finiteComponent_finiteIdeleAction O g u' hf]
  · rw [finiteComponent_placeProjection_of_ne O h, finiteComponent_placeProjection_of_ne O fun e => h (MulAction.injective g e), map_one]
theorem placeProjection_idem (E : Dat l) (O : Obj E) : ∀ w a, O.pr w (O.pr w a) = O.pr w a := fun w a =>
  idele_ext₄ O fun u => by
    by_cases h : u = w
    · subst h; rw [finiteComponent_placeProjection_self, finiteComponent_placeProjection_self]
    · rw [finiteComponent_placeProjection_of_ne O h, finiteComponent_placeProjection_of_ne O h]
theorem placeProjection_placeProjection_of_ne (E : Dat l) (O : Obj E) : ∀ w w' a, w ≠ w' → O.pr w (O.pr w' a) = 0 :=
  fun w w' a hw => idele_ext₄ O fun u => by
    rw [finiteComponent_actionModule_zero]
    by_cases h : u = w
    · subst h; rw [finiteComponent_placeProjection_self, finiteComponent_placeProjection_of_ne O hw]
    · rw [finiteComponent_placeProjection_of_ne O h]
theorem f_sep (E : Dat l) (O : Obj E) : ∀ a, (∀ w, O.pr w a = 0) → a = 0 := fun a h =>
  idele_ext₄ O fun w => by
    have := finiteComponent_placeProjection_self O w a
    rw [h w, finiteComponent_actionModule_zero] at this
    rw [← this, finiteComponent_actionModule_zero]
theorem placeProjection_mem_unitSubmodule (E : Dat l) (O : Obj E) : ∀ w, ∀ a ∈ O.U, O.pr w a ∈ O.U := fun w a ha => by
  rw [O.hU] at ha ⊢
  intro u hu
  by_cases h : u = w
  · subst h; rw [finiteComponent_placeProjection_self]; exact ha u hu
  · rw [finiteComponent_placeProjection_of_ne O h]; exact one_mem _
theorem f_full (E : Dat l) (O : Obj E) : ∀ i (γ : E.Γ) a, O.pr (γ • E.y i) a ∈ O.U := fun i γ a => by
  rw [O.hU]
  intro u hu
  rw [finiteComponent_placeProjection_of_ne O fun e => hu i γ e.symm]
  exact one_mem _
theorem f_glue (E : Dat l) (O : Obj E) : ∀ f : IdelicClassFields.Pl E.K → ActionModule O.aJ,
    (∀ w, O.pr w (f w) = f w ∧ f w ∈ O.U) → ∃ a ∈ O.U, ∀ w, O.pr w a = f w := fun f hf => by
  let S : Finset (IdelicClassFields.Pl E.K) := (Finset.univ : Finset (E.T × E.Γ)).image fun q => q.2 • E.y q.1
  have hS : ∀ w, w ∉ S → evI w (1, (f w).val) ∈ LocalUnitGroup w := fun w hw =>
    (O.hU _).1 (hf w).2 w fun P γ e => hw (Finset.mem_image.2 ⟨(P, γ), Finset.mem_univ _, e⟩)
  obtain ⟨y, hy⟩ := exists_unit (E := E.K) (fun w => (evI w (1, (f w).val) : AdicCompletionAt w))
    (fun w => Units.ne_zero _) (S.finite_toSet.subset fun w hw => by
      by_contra hn
      exact hw (mem_localUnitGroup_iff_valued.1 (hS w hn)))
  have ey : ∀ w, evI w (1, (ActionModule.mk O.aJ y).val) = evI w (1, (f w).val) := fun w => Units.ext (hy w)
  refine ⟨ActionModule.mk O.aJ y, (O.hU _).2 fun w hw => ?_, fun w => idele_ext₄ O fun u => ?_⟩
  · rw [ey]
    by_cases h : w ∈ S
    · obtain ⟨⟨P, γ⟩, -, e⟩ := Finset.mem_image.1 h
      exact absurd e (hw P γ)
    · exact hS w h
  · rw [← (hf w).1]
    by_cases h : u = w
    · subst h; rw [finiteComponent_placeProjection_self, finiteComponent_placeProjection_self, ey]
    · rw [finiteComponent_placeProjection_of_ne O h, finiteComponent_placeProjection_of_ne O h]
theorem f_c_sq (E : Dat l) (_O : Obj E) : ∀ j, E.c j * E.c j = 1 := fun j => Subtype.ext (WeilGroupLocal.F.conj_sq (E.hc j))
theorem f_c_ne (E : Dat l) (_O : Obj E) : ∀ j, E.p (E.c j) ≠ 1 := fun j h => by
  have := tc E
  have m := E.p_one.1 h
  obtain ⟨φ, -, hφ⟩ := E.hc j
  exact IsTotallyComplex.complexEmbedding_not_isReal (φ.comp E.K.val.toRingHom) (RingHom.ext fun x =>
    (hφ x).symm.trans (congrArg φ (mem_Gal.1 m _ x.2)))
theorem mem_unitSubmodule_of_nsmul_mem (E : Dat l) (O : Obj E) : ∀ a, l • a ∈ O.U → a ∈ O.U := fun a ha => by
  rw [O.hU] at ha ⊢
  intro w hw
  have h := ha w hw
  have e : ((1, (l • a).val) : IdeleGroup₂ E.K) = (1, a.val) ^ l :=
    Prod.ext (one_pow l).symm (by rw [ActionModule.val_nsmul]; rfl)
  rw [e, map_pow, mem_localUnitGroup_iff_ord, ← zpow_natCast, localOrd_zpow] at h
  rw [mem_localUnitGroup_iff_ord]
  have := E.prime.ne_zero
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (by exact_mod_cast h) this
  · exact h
theorem f_inj (E : Dat l) (O : Obj E) : Function.Injective O.κ := fun a b h => by
  obtain ⟨P, hP⟩ := Ideal.exists_maximal AlgebraicIntegers₂
  let w : IdelicClassFields.Pl E.K := (ptP E.K E.fd P hP).v
  have h1 : evI w (1, (O.κ a).val) = evI w (1, (O.κ b).val) := by rw [h]
  rw [O.hκ, O.hκ] at h1
  have h2 : evI w (principalIdele₃ E.K a.val) = evI w (principalIdele₃ E.K b.val) := h1
  rw [ideleComponent_principalIdele, ideleComponent_principalIdele] at h2
  exact ActionModule.ext (Units.ext ((algebraMap E.K (AdicCompletionAt w)).injective (congrArg Units.val h2)))
theorem f_ker (E : Dat l) (O : Obj E) : ∀ a, O.Φ (O.κ a) = 0 := fun a => by
  have := tc E
  refine ActionModule.ext ?_
  rw [O.hΦ, O.hκ]
  change globalArtinMap E.K (1, (principalIdele₃ E.K a.val).2) = 1
  have split : ((1, (principalIdele₃ E.K a.val).2) : IdeleGroup₂ E.K) = principalIdele₃ E.K a.val * (((principalIdele₃ E.K a.val).1)⁻¹, 1) :=
    Prod.ext (mul_inv_cancel _).symm (mul_one _).symm
  rw [split, map_mul, (IdelicClassFields.classFieldTheoryStatements_holds.gr E.K).2.1 a.val, one_mul]
  have e : ((principalIdele₃ E.K a.val).1)⁻¹ = (1, ((principalIdele₃ E.K a.val).1)⁻¹.2) :=
    Prod.ext (funext fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2
      (IsTotallyComplex.isComplex _))) rfl
  rw [e]
  exact (globalArtinMap_spec IdelicClassFields.classFieldTheoryStatements_holds.gr E.K).2.2.2 _
end GaloisCohomology
end GaloisLiftingCohomology
end
end
end ComplementsTheory
