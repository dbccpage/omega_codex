import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.Main
import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Points
import Gln.ArtinConjecture.AllFields.GaloisPoints.ThinPoints
namespace ArtinAllFields.EisensteinLadder.SiteGal
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R B : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing B] {n : ℕ} {S T : F.Lev} {b : Frame F}

theorem krull [IsCNL R] {J : Ideal R} {x} (h : ∀ k : ℕ, x ∈ J ⊔ maximalIdeal R ^ k) : x ∈ J := by
  refine Ideal.Quotient.eq_zero_iff_mem.1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ J) _ (maximalIdeal.isMaximal R).ne_top).le
    ((Submodule.mem_iInf _).2 fun k => ?_))
  rw [Ideal.smul_top_eq_map]
  exact Ideal.mem_quotient_iff_mem_sup.2 (sup_comm J _ ▸ h k)

open TensorProduct in
theorem mem_map_iInf {ι : Type} [Fintype ι] {f : B →+* R} (fl : f.Flat) (I : ι → Ideal B) {a} (h : ∀ i, a ∈ (I i).map f) : a ∈ (⨅ i, I i).map f := by
  classical
  algebraize [f]
  let l := LinearMap.pi fun i => (I i).mkQ
  obtain ⟨t, e⟩ := (Module.Flat.lTensor_exact R l.exact_subtype_ker_map (a ⊗ₜ 1)).1 <| (piRight B B R _).map_eq_zero_iff.1 <| funext fun i =>
    (tensorQuotEquivQuotSMul R (I i)).map_eq_zero_iff.1 <| (tensorQuotEquivQuotSMul_tmul_mk (I i) a 1).trans <| by
      rw [one_smul, Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map]; exact h i
  rw [show a = TensorProduct.rid B R (a ⊗ₜ 1) by simp, ← e]
  clear e
  induction t with
  | zero => simp
  | add x y a b => simpa only [map_add] using add_mem a b
  | tmul x y =>
    rw [LinearMap.lTensor_tmul, rid_tmul, Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f (Ideal.mem_iInf.2 fun i => (Submodule.Quotient.mk_eq_zero _).1 (congrFun y.2 i)))

theorem thin_le (P : GPt F n B) (f : B →+* R) (w) : (P.map f).thinIdeal w ≤ (P.thinIdeal w).map f := by
  simp only [GPt.thinIdeal, Ideal.map_iSup]
  refine iSup₂_mono fun v _ => Ideal.span_le.2 ?_
  rintro _ ⟨i, k, rfl⟩
  simpa [Matrix.one_apply] using Ideal.mem_map_of_mem f (I := P.trivialityIdeal (w v)) (Ideal.subset_span ⟨i, k, rfl⟩)

theorem apart [IsCNL R] (𝒜 : Base O n b S) (h : Ready n b S) {c : 𝒜.A →+* R} (e : (maximalIdeal R).comap c = 𝒜.AugmentationIdealModP) {g} (inf : ¬ IsOfFinOrder (S.toCl g))
    {I J : Finset (Fin (n + 1))} (q : ∏ i ∈ I, residue R (c (𝒜.P.χ i g)) = ∏ i ∈ J, residue R (c (𝒜.P.χ i g))) : I = J := by
  have sep : ∀ w ∈ S.primes, Deep w → (𝒜.P.map c).Sep w := fun w m d i l ne => .of_map (residue R) _ (((InitialPoints₂.isSeed h e).spans h.toOk).2.2 w m d ne)
  obtain ⟨y, ⟨y1, y2⟩, -⟩ := 𝒜.isLocPt.existsUnique_inOrder h.deep (algebraMap O _) c (maximalIdeal R) (fun j => e.ge (InitialPoints₂.t_mem 𝒜 j)) sep
  have s : 𝒜.Sends c y := ⟨e.ge, y1, y2⟩
  have hU := BaseChange₃.hypU_of_full h.large.toFull
  let χ := (Units.map (residue R : R →* ResidueField R)).comp y.chr
  have k (i) : (χ (S.glob i (S.toCl g))).val = residue R (c (𝒜.P.χ i g)) := InitialPoints₂.chr_eq s le_rfl h.deep sep (residue R) i (a := S.sec (S.toCl g)) (g := g) (fun x z => by
    have := congr_fun₂ (map_orderMul (𝒜.P.map c).t (residue R) x z) i i
    rwa [show residue R ∘ (𝒜.P.map c).t = 0 from funext fun j => (residue_eq_zero_iff _).2 (e.ge (InitialPoints₂.t_mem 𝒜 j)), triangularAlgebraMul_zero_diag] at this) (by simp [hU.artin_section])
  let γ (i) := (if i ∈ I then S.toCl g else 1) / if i ∈ J then S.toCl g else 1
  have one : χ (∏ i, S.glob i (γ i)) = 1 := by
    simp only [γ, map_div, Finset.prod_div_distrib, div_eq_one, apply_ite (S.glob _), map_one]
    simpa [Units.ext_iff, k] using q
  ext i
  have := BaseChange₃.general_faithful hU (InitialPoints₂.generic h e s).1 (g := γ) ((InitialPoints₂.ker_res y).le ((RingHom.sub_mem_ker_iff _).2 ((congrArg Units.val one).trans (map_one ((residue R).comp y)).symm))) i
  by_cases a : i ∈ I <;> by_cases b : i ∈ J <;> simp [γ, a, b, inf] at this ⊢

theorem ready_mono (h : Ready (n + 1) b S) (le : S.DeepLE T) (hT : T.Large) (hi : ∀ w ∈ T, w ∉ S → ∃ g : F.G, ↑g ∈ w.D ∧ ¬ IsOfFinOrder (S.toCl g)) :
    Ready (n + 1) b T := by
  obtain ⟨O, _, _⟩ : ∃ (O : Type) (_ : CommRing O), IsCoef p O := ⟨_, _, BaseChange₃.FormalExpansion.isCoef_witt p (AlgebraicClosure (ZMod p))⟩
  obtain ⟨𝒜⟩ : Nonempty (Base O (n + 1) b S) := nonempty_base ..
  obtain ⟨C, _, _, c, H⟩ := InitialPoints₂.exists_cmp (𝒜.normal h.toClean).2.2
  have e := H.comap.trans (InitialPoints₂.I0_eq 𝒜).symm
  have s : (InitialPoints₂.pt c).IsApartAtNewDeepPrimes T := fun w m => by
    rw [Finset.mem_sdiff, T.mem_primes, S.mem_primes] at m
    obtain ⟨g, d, inf⟩ := hi _ m.1 m.2
    have dp : Deep w := le.deep _ m.1 m.2
    replace d : g ∈ Dec w := d
    have k (z : Point (Y (n + 1) b S)) (i) : z.pt.δ w i g = z.pt.χ i g := by
      have P := z.isPt
      have u := congrArg El.y ((P.uni w).uinv z.pt.t).2.1
      simp only [groupMul_y_eq_algebraMul, P.k_tame w dp.not_wild, orderMul_one] at u
      simp only [GPt.δ, GPt.loc, unipotentConj, groupMul_y_eq_algebraMul, P.k_tame w dp.not_wild, orderMul_one, u]
      exact congr_fun₂ (one_orderMul _ _) i i
    refine ⟨dp, fun I J _ q => apart 𝒜 h e inf ?_⟩
    have := q g d (dp.2 ⟨d, g.2⟩)
    simp only [k (InitialPoints₂.pt c)] at this
    exact this
  exact ⟨((InitialPoints₂.isSeed h e).at h.toOk le.le s).seeded (h.toClean.mono le.le (s.isDeep h.deep)), h.std, hT⟩

theorem frob_eq [IsCNL R] {P : GPt F n R} {A} (h : IsLocPt (.std F A) S P) (t : P.t = 0) {w : Place p} (dp : Deep (F.prime w)) {g : F.G} (fr : w.IsFrob F.G g) {i l}
    (e : P.χ i g = P.χ l g) : P.χ i (frob (F.prime w)) = P.χ l (frob (F.prime w)) := by
  let χ (i) : F.G →* R := ⟨⟨P.χ i, by simp [GPt.χ, h.one]⟩, fun x y => by simp only [GPt.χ, h.mul, groupMul_y_eq_algebraMul, t, triangularAlgebraMul_zero_diag]⟩
  obtain ⟨γ, fr⟩ : ∃ γ : F.G, (F.prime w).place.IsFrob F.G (γ * g * γ⁻¹ : F.G) := ⟨⟨_, F.mover_mem w⟩, by rw [← F.mover_smul w]; exact fr.smul (F.mover_mem w)⟩
  generalize F.prime w = v at *
  let D := Ideal.span {P.χ i (frob v) - P.χ l (frob v)}
  obtain ⟨H, no, mem⟩ : ∃ H : Subgroup F.G, H.Normal ∧ ∀ x, x ∈ H ↔ P.χ i x - P.χ l x ∈ maximalIdeal R * D :=
    let ψ (i) := ((Ideal.Quotient.mk (maximalIdeal R * D)).toMonoidHom.comp (χ i)).toHomUnits
    ⟨(ψ i / ψ l).ker, inferInstance, fun x => (div_eq_one (a := ψ i x) (b := ψ l x)).trans (Units.ext_iff.trans Ideal.Quotient.eq)⟩
  have cl : IsClosed (H : Set F.G) := isClosed_iff_frequently.2 fun x f => (mem x).2 (krull fun k => by
    have c (i) : ∀ᶠ y in nhds x, P.χ i y - P.χ i x ∈ maximalIdeal R ^ k := by
      obtain ⟨N, -, -, c⟩ := h.cont_y i i
      rw [ringJacobson_eq_maximalIdeal] at c
      exact (c k x).mono fun _ m => (Ideal.mul_le_inf m).1
    obtain ⟨y, m, a, b⟩ := (f.and_eventually ((c i).and (c l))).exists
    exact Submodule.mem_sup.2 ⟨_, (mem y).1 m, _, sub_mem b a, by ring⟩)
  have τ : tau v ∈ H := by
    have pw (y : Mat n R) (k i) : opow 0 y k i i = y i i ^ k := by
      induction k with
      | zero => simp
      | succ k ih => rw [opow_succ, triangularAlgebraMul_zero_diag, ih, pow_succ]
    have ch (i) : P.χ i (tau v) = 1 + ∑ k, P.η v k * (P.χ i (frob v) - 1) ^ k.1 := by simp [GPt.χ, h.chart v dp, orderPolyShift, Matrix.sum_apply, t, pw]
    simp only [mem, ch, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
    exact sum_mem fun k _ => Ideal.mul_mem_mul (by simpa [GPt.coord, Frame.o] using h.mem (.η v k))
      (Ideal.mem_span_singleton.2 (.trans (by rw [sub_sub_sub_cancel_right]) (sub_dvd_pow_sub_pow _ _ _)))
  have : (frob v)⁻¹ * (γ * g * γ⁻¹) ∈ H := (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).1
    (dp.marked.isTau.I_le dp.1 (H := H.map (Subgroup.subtype _)) (cl.isCompact.image continuous_subtype_val).isClosed ⟨_, τ, rfl⟩ ((isFrob_frob v).isFrob_iff.1 fr))
  rw [H.mul_mem_cancel_right (no.conj_mem g (by simp [mem, e]) γ), inv_mem_iff, mem] at this
  obtain ⟨z, m, q⟩ := Ideal.mem_mul_span_singleton.1 this
  exact (isUnit_one_sub_self_of_mem_nonunits z m).mul_left_cancel (by linear_combination -q)

theorem sub_notMem {A} (𝒜 : Base O (n + 1) (.std F A) S) (h : Ready (n + 1) (.std F A) S) {g : F.G}
    (hg : ¬ IsOfFinOrder (S.toCl g) ∨ ∃ w ∈ S, w ∉ pPlaces p ∧ w.IsFrob F.G g) {i l} (ne : i ≠ l) : 𝒜.P.χ i g - 𝒜.P.χ l g ∉ 𝒜.AugmentationIdealModP := fun m => by
  obtain ⟨C, _, _, c, H⟩ := InitialPoints₂.exists_cmp (𝒜.normal h.toClean).2.2
  have e := H.comap.trans (InitialPoints₂.I0_eq 𝒜).symm
  have k {x y} (m : x - y ∈ 𝒜.AugmentationIdealModP) : residue C (c x) = residue C (c y) := Ideal.Quotient.eq.2 (map_sub c x y ▸ e.ge m)
  obtain inf | ⟨w, s, tame, fr⟩ := hg
  · exact ne (Finset.singleton_injective (apart 𝒜 h e inf (by simpa using k m)))
  have dp : (F.prime w).place.IsDeep F.G := by rw [← F.mover_smul w]; exact ((h.deep w s).resolve_left tame).smul (F.mover_mem w)
  have := (𝒜.normal h.toClean).1
  have := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk 𝒜.AugmentationIdealModP) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk 𝒜.AugmentationIdealModP) Ideal.Quotient.mk_surjective
  exact (((InitialPoints₂.isSeed h e).spans h.toOk).2.2 (F.prime w) (by simpa) dp ne).ne_zero (sub_eq_zero.2 (k (Ideal.Quotient.eq.1
    (frob_eq (𝒜.isLocPt.map (Ideal.Quotient.mk 𝒜.AugmentationIdealModP)) (funext fun j => Ideal.Quotient.eq_zero_iff_mem.2 (InitialPoints₂.t_mem 𝒜 j)) dp fr (Ideal.Quotient.eq.2 m)))))

theorem nat_eq (f : ℤ_[p] →+* R) {d : ℕ} (ne : d ≠ 0) : ∃ k : ℕ, Associated (d : R) (p ^ k) := by
  obtain ⟨k, a⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := (d : ℤ_[p])) (mod_cast ne) PadicInt.irreducible_p
  exact ⟨k, by simpa using a.map f⟩

end ArtinAllFields.EisensteinLadder.SiteGal
