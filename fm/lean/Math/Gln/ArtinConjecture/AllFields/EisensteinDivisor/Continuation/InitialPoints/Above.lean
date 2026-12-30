import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.BaseRing
import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPoints
import Gln.ArtinConjecture.AllFields.GaloisPoints.Cone
import Gln.ArtinConjecture.AllFields.GaloisPoints.TorusMap
import Gln.ArtinConjecture.AllFields.GaloisPoints.PointsAndPrimes
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.InitialPoints₂
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O A R R' : Type} [CommRing O] [IsCoef p O] [CommRing A] [CommRing R] [CommRing R']
  {S T : F.Lev} {n : ℕ} {b : Frame F}

section block
abbrev top (y : Mat (n + 1) R) : Mat n R := y.submatrix Fin.castSucc Fin.castSucc

theorem top_one : top (1 : Mat (n + 1) R) = 1 := Matrix.submatrix_one _ (Fin.castSucc_injective _)
theorem top_tri {up} {y : Mat (n + 1) R} (h : y ∈ Gal.tri _ R up) : top y ∈ Gal.tri n R up := fun _ _ o => h _ _ o
theorem top_uni {up} {y : Mat (n + 1) R} (h : IsUni up y) : IsUni up (top y) := ⟨top_tri h.1, fun _ => h.2 _⟩

theorem wt_castSucc (t : Fin (n + 1) → R) (i k : Fin (n + 1)) : wt t i.castSucc k.castSucc = wt (Fin.init t) i k := by
  rw [wt, Fin.prod_univ_castSucc, if_neg (by simp only [Fin.val_castSucc, Fin.val_last]; omega), mul_one]; rfl

variable {t : Fin (n + 1) → R} (h0 : t (.last n) = 0)
include h0

theorem top_omul_eq_omul_init (x y) : top (triangularAlgebraMul t x y) = triangularAlgebraMul (Fin.init t) (top x) (top y) := by
  ext i k
  have z : cst t i.castSucc (.last _) k.castSucc = 0 := Finset.prod_eq_zero (Finset.mem_univ (.last n)) (by
    rwa [if_pos (by simp only [Fin.val_castSucc, Fin.val_last]; omega)])
  have e (m : Fin (n + 1)) : cst t i.castSucc m.castSucc k.castSucc = cst (Fin.init t) i m k := by
    rw [cst, Fin.prod_univ_castSucc, if_neg (by simp only [Fin.val_castSucc, Fin.val_last]; omega), mul_one]; rfl
  simp [orderMul_apply, Fin.sum_univ_castSucc (n := n + 1), z, e]

theorem omul_last_last (x y) : triangularAlgebraMul t x y (.last _) (.last _) = x (.last _) (.last _) * y (.last _) (.last _) := by
  have z (m : Fin (n + 1)) : cst t (.last _) m.castSucc (.last _) = 0 := Finset.prod_eq_zero (Finset.mem_univ (.last n)) (by
    rwa [if_pos (by simp only [Fin.val_castSucc, Fin.val_last]; omega)])
  simp [orderMul_apply, Fin.sum_univ_castSucc (n := n + 1), z]

theorem top_uconj {up k} (hk : IsUni up k) (g : El (n + 1) R) (g' : El n R) (e : g'.y = top g.y) :
    (unipotentConj (Fin.init t) (top k) g').y = top (unipotentConj t k g).y := by
  have a := congrArg (fun g => top g.y) (hk.uinv t).2.1
  have c := congrArg El.y ((top_uni hk).uinv (Fin.init t)).2.2
  simp only [groupMul_y_eq_algebraMul, top_omul_eq_omul_init h0, El.one_y, top_one] at a c
  have : top (uinv t k) = uinv (Fin.init t) (top k) := by rw [← orderMul_one (Fin.init t) (top (uinv t k)), ← c, ← orderMul_assoc, a, one_orderMul]
  simp only [unipotentConj, groupMul_y_eq_algebraMul, top_omul_eq_omul_init h0, this, e]

theorem charpolyRev_top (y) : (toMat t y).charpolyRev =
    (toMat (Fin.init t) (top y)).charpolyRev * (1 - Polynomial.C (y (.last _) (.last _)) * Polynomial.X) := by
  have z (m : Fin (n + 1)) : wt t (.last _) m.castSucc = 0 := Finset.prod_eq_zero (Finset.mem_univ (.last n)) (by
    rwa [if_pos (by simp only [Fin.val_castSucc, Fin.val_last]; omega)])
  rw [Matrix.charpolyRev, Matrix.det_succ_row _ (.last _), Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add, Even.neg_one_pow ⟨_, rfl⟩,
    one_mul, mul_comm, Matrix.charpolyRev]
  · refine congrArg₂ _ (congrArg _ (Matrix.ext fun i k => ?_)) (by simp [toMat_apply])
    simp [toMat_apply, wt_castSucc, Matrix.one_apply]
  · intro m _; simp [toMat_apply, z, (Fin.castSucc_lt_last m).ne']
end block

theorem above_map {P : GPt F n R} {x : Pt O (T.Tor (n + 1)) R} (h : P.Above x) (g : R →+* R') [IsLocalHom g] : (P.map g).Above (x.map g) where
  t_mem j u := h.t_mem j (.of_map g _ u)
  span := by
    have : Submodule.span R (Set.range fun g => (P.x g).y) ≤ (Submodule.span R' (Set.range fun a => ((P.map g).x a).y)).comap g.toSemilinearMap.mapMatrix :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun a => Submodule.subset_span ⟨a, rfl⟩)
    refine top_unique fun m _ => m.induction_on' (zero_mem _) (fun _ _ => add_mem) fun i k r => ?_
    simpa using Submodule.smul_mem _ r (Submodule.mem_comap.1 (this (h.span.ge (Submodule.mem_top (x := Matrix.single i k 1)))))
  wild v w a m i := by rw [GPt.δ_map, h.wild v w a m, Pt.coe_chr_map]
  diag a i u := h.diag a i (.of_map g _ (by rw [map_sub]; exact u))
  tame v m w := by
    obtain ⟨k, u, H⟩ := h.tame v m w
    refine ⟨k.map g, ⟨fun i l o => by simp [u.1 i l o], fun i => by simp [u.2]⟩, fun a m => ?_⟩
    rw [show unipotentConj (P.map g).t (k.map g) ((P.map g).x a) = _ from (map_uconj P.t g k (P.x a)).symm]
    exact ⟨fun i l o => (congrArg g ((H a m).1 i l o)).trans g.map_zero, fun i => congrArg g ((H a m).2 i)⟩

theorem above_trunc {P : GPt F (n + 1) R} {x : Pt O (T.Tor (n + 2)) R} (h : P.Above x) (h0 : P.t (.last n) = 0)
    (uni : ∀ v, IsUni (!up v) (P.k v)) : (P.trunc b).Above (x.pull (T.trunc _)) where
  t_mem j := h.t_mem _
  span := by
    have : Submodule.span R (Set.range fun g => (P.x g).y) ≤ (Submodule.span R (Set.range fun a => ((P.trunc b).x a).y)).comap
        (⟨⟨top, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : Mat (n + 1) R →ₗ[R] Mat n R) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun a => Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨s, hs⟩ := (Fin.castSucc_injective (n + 1)).hasLeftInverse
    refine top_unique fun m _ => ?_
    rw [show m = top (m.submatrix s s) by simp [top, hs.comp_eq_id]]
    exact this (h.span.ge (Submodule.mem_top (x := m.submatrix s s)))
  wild v w a m i := by
    rw [Pt.chr_pull, trunc_emb, ← h.wild v w a m]
    exact congrFun₂ (top_uconj h0 (uni v) (P.x a) ((P.trunc b).x a) rfl) i i
  diag a i := by rw [Pt.chr_pull, show T.trunc _ (T.glob i _) = _ from trunc_emb i _]; exact h.diag a i.castSucc
  tame v m w := by
    obtain ⟨k, u, H⟩ := h.tame v m w
    refine ⟨top k, top_uni u, fun a m => ?_⟩
    rw [show (unipotentConj (P.trunc b).t (top k) ((P.trunc b).x a)).y = _ from top_uconj h0 u (P.x a) _ rfl]
    exact ⟨top_tri (H a m).1, fun i => by rw [Pt.chr_pull, trunc_emb]; exact (H a m).2 _⟩

theorem span_of_spans [IsLocalRing R] {P : GPt F n R} (h : (P.map (residue R)).Spans) : Submodule.span R (Set.range fun g => (P.x g).y) = ⊤ := by
  have : RingHomSurjective (residue R) := ⟨residue_surjective⟩
  have : ⊤ ≤ (Submodule.span R (Set.range fun g => (P.x g).y)).map (residue R).toSemilinearMap.mapMatrix :=
    (Eq.ge h).trans (Submodule.span_le.2 (Set.image_subset_iff.2 fun g _ => ⟨_, Submodule.subset_span ⟨g, rfl⟩, rfl⟩))
  refine top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (maximalIdeal_le_jacobson _) fun y _ => ?_)
  obtain ⟨z, hz, e⟩ := this (Submodule.mem_top (x := y.map (residue R)))
  refine Submodule.mem_sup.2 ⟨z, hz, y - z, ?_, by abel⟩
  rw [Matrix.matrix_eq_sum_single (y - z)]
  refine sum_mem fun i _ => sum_mem fun k _ => ?_
  simpa using Submodule.smul_mem_smul (show y i k - z i k ∈ maximalIdeal R from Ideal.Quotient.eq.1 (congrFun₂ e i k).symm)
    (Submodule.mem_top (R := R) (x := Matrix.single i k (1 : R)))

theorem exists_char [IsCNL A] [Nontrivial R] {P : GPt F n A} (h : IsLocPt b T P) (f : A →+* R) (i)
    (mul : ∀ g g', f (P.χ i (g * g')) = f (P.χ i g) * f (P.χ i g')) : ∃ χ : T.LevelClassGroup →* R, ∀ g, χ (T.toCl g) = f (P.χ i g) := by
  obtain ⟨B, _, _, q, _, f, inj, rfl⟩ : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (q : A →+* B) (_ : IsLocalHom q) (f' : B →+* R),
      Function.Injective f' ∧ f = f'.comp q :=
    ⟨f.range, _, isCNL_of_surjective_of_nontrivial _ f.rangeRestrict_surjective, _, .of_surjective _ f.rangeRestrict_surjective, f.range.subtype, Subtype.val_injective, rfl⟩
  have h' := h.map q
  let χ : F.G →* Bˣ := MonoidHom.toHomUnits ⟨⟨(P.map q).χ i, by rw [GPt.χ, h'.one]; simp⟩, fun _ _ => inj ((mul _ _).trans (f.map_mul _ _).symm)⟩
  have e (g) : (χ g).1 = ((P.map q).x g).y i i := rfl
  have has : T.Has χ := T.has_of_adic (maximalIdeal B) h'.p_mem (fun g => by simpa [e, GPt.coord, Frame.o] using h'.mem (.y g i i))
    (isCont_char_iff.1 (h'.cont_y i i)) fun w hw g hg => Units.ext (by rw [e, h'.unr g ⟨w, hw, hg⟩]; simp)
  exact ⟨f.toMonoidHom.comp ((Units.coeHom B).comp (T.desc χ)), fun g => congrArg (fun u : Bˣ => f u) (T.desc_toCl has g)⟩

theorem locPt (𝒜 : Base O n b S) (le : S ≤ T) : IsLocPt b T 𝒜.P := ⟨(isLocPt 𝒜).1.mono le, (isLocPt 𝒜).2, (isLocPt 𝒜).3⟩

theorem deep_of_mem (h : T.IsDeep) {v} (m : v ∈ T.primes) (w : ¬ Wild v) : Deep v := (h _ (T.mem_primes.1 m)).resolve_left w

theorem link_of_mem {N} {ℓ : Fin N → Fin N → Ideal T.Λ} (h : T.IsSeed ℓ) {i k} (lt : i < k) (z : T.zeta ∈ ℓ i k) : T.IsLink (ℓ i k) := by
  obtain ⟨l, -, a, u⟩ := h k (by omega)
  rwa [u i lt z]

variable [IsLocalRing R] {𝒜 : Base O n b S} {f : 𝒜.A →+* R} {x : Pt O (T.Tor (n + 1)) R}

theorem ker_res (f : A →+* R) : RingHom.ker ((residue R).comp f) = (maximalIdeal R).comap f := Ideal.ext fun _ => residue_eq_zero_iff _

abbrev pt (f : 𝒜.A →+* R) : Point (Y n b S) := ⟨((residue R).comp f).comp 𝒜.ι⟩

theorem pt_le (h : 𝒜.AugmentationIdealModP ≤ (maximalIdeal R).comap f) : I0 n b S ≤ (pt f).ker := fun _ hy =>
  (residue_eq_zero_iff _).2 (h (Ideal.mem_map_of_mem _ hy))

theorem at_le {z : Point (Y n b S)} (h : I0 n b S ≤ z.ker) (le : S ≤ T) : I0 n b T ≤ (z.at le).ker := by
  rw [Point.ker_comap]
  exact Ideal.span_le.2 (Set.insert_subset (Ideal.mem_comap.2 (by rw [map_natCast]; exact h (Ideal.subset_span (.inl rfl))))
    (Set.range_subset_iff.2 fun j => Ideal.mem_comap.2 (by rw [lower_t]; exact h (Ideal.subset_span (.inr ⟨j, rfl⟩)))))

theorem at_self (z : Point (Y n b S)) : z.at le_rfl = z := by rw [Point.at, lower_refl]; rfl

variable (h : 𝒜.Sends f x) (le : S ≤ T)
include h le

theorem dict (ok : Ok n b T) : T.eis O _ ≤ x.centre ∧ T.ratios x.centre = ((pt f).at le).characterRatioPrimes ∧
    ∀ I, T.IsFamily I ∧ T.famIdeal O I ≤ x.centre ↔ ((pt f).at le).Contributes I := by
  have e : (upt n b T).map (𝒜.ι.comp (Gal.lower n b le)) = 𝒜.P := congrArg (GPt.map · 𝒜.ι) (universalPoint_map_lower n b le)
  have e' : (upt n b T).map (((residue R).comp f).comp (𝒜.ι.comp (Gal.lower n b le))) = (𝒜.P.map f).map (residue R) := (pt f).pt_at le
  rw [← show RingHom.ker (x.map (residue R)) = x.centre from ker_res x]
  exact torus_ker (𝒜.ι.comp (Gal.lower n b le)) (ι := algebraMap O _) (f := (residue R).comp f) (x := x.map (residue R)) (by rw [e]; exact h.torus.map _)
    (by rw [e']; exact fun w m d i => (residue_eq_zero_iff _).2 (h.order w m d i)) ok (at_le (pt_le h.le) le)

theorem isT_iff (ok : Ok n b T) (seed : T.IsSeed (T.ratios x.centre)) (chain : T.IsChain (T.ratios x.centre)) (j : Fin n) {a} (ha : a ∈ T.U) :
    T.IsChartUnit x.centre j.succ a ↔ (𝒜.P.map ((residue R).comp f)).tripleAt T j a ≠ 0 := by
  rw [IsChartUnit]
  rw [(dict h le ok).2.1] at seed chain ⊢
  have z := chain j.castSucc j.succ rfl
  obtain ⟨u, u0, e⟩ := tripleAt_eq_dzeta (at_le (pt_le h.le) le) ok j (BaseChange₃.isSimple_of_isLink (link_of_mem seed Fin.castSucc_lt_succ z))
  have k : ((pt f).at le).pt.tripleAt T j a = 0 ↔ T.zetaDifferential (T.kummerClass a) ∈ ((pt f).at le).characterRatioPrimes j.castSucc j.succ := by
    rw [e a ha, mul_eq_zero, or_iff_right u0]
    exact SetLike.ext_iff.1 (Ideal.ker_quotient_lift ((pt f).at le).f (at_le (pt_le h.le) le)) _
  rw [Point.pt_at] at k
  refine Iff.trans ⟨fun H => H.2 _ Fin.castSucc_lt_succ z, fun H => ⟨ha, fun i lt m => ?_⟩⟩ k.not.symm
  obtain ⟨l, -, -, un⟩ := seed j.succ (Nat.succ_pos _)
  rwa [un i lt m, ← un _ Fin.castSucc_lt_succ z]

theorem sep (ok : Ok n b T) (seed : T.IsSeed (T.ratios x.centre)) : ∀ w ∈ T.primes, Deep w → (𝒜.P.map f).Sep w := by
  intro w hw d
  have h0 := at_le (pt_le h.le) le
  rw [(dict h le ok).2.1] at seed
  have (i l) (lt : i < l) : IsUnit ((𝒜.P.map f).χ i (frob w) - (𝒜.P.map f).χ l (frob w)) := by
    by_contra u
    have c := (collides_spots h0 (i := i) (l := l) w.place).2 (by
      rw [F.prime_place]; exact collides_of_frob h0 d (by rw [Point.pt_at]; exact Ideal.Quotient.eq.2 u))
    obtain ⟨_, hp⟩ := spots_prime h0 i l
    rw [T.mem_primes] at hw
    exact (link_of_mem seed lt (BaseChange₃.zeta_mem_of_collides ⟨_, hw, d.not_wild⟩ hp hw c)).free _ hw c
  exact fun i l ne => ne.lt_or_gt.elim (this i l) fun lt => IsUnit.sub_iff.1 (this l i lt)

variable (deep : T.IsDeep) (hs : ∀ w ∈ T.primes, Deep w → (𝒜.P.map f).Sep w)
include deep hs

theorem chr_eq [Nontrivial R'] (π : R →+* R') (i) (mul : ∀ y z, π (triangularAlgebraMul (𝒜.P.map f).t y z i i) = π (y i i) * π (z i i)) {a : T.H} {g : F.G}
    (e : T.art a = T.toCl g) : π (x.chr (T.emb i a)) = π ((𝒜.P.map f).χ i g) := by
  have H := locPt 𝒜 le
  obtain ⟨χ, hχ⟩ := exists_char H (π.comp f) i fun g g' => by
    rw [GPt.χ, H.mul]; exact (congrArg (fun y : Mat n R => π (y i i)) (map_orderMul ..)).trans (mul _ _)
  have cj {up k} (u : IsUni up k) (y : El n R) : π ((unipotentConj (𝒜.P.map f).t k y).y i i) = π (y.y i i) := by
    have := congrArg (fun g : El n R => π (g.y i i)) (u.uinv (𝒜.P.map f).t).2.1
    simp only [unipotentConj, groupMul_y_eq_algebraMul, mul, El.one_y, Matrix.one_apply_eq, map_one] at this ⊢
    rw [mul_right_comm, this, one_mul]
  have loc (v) (m : v ∈ T.primes) (g) (hg : g ∈ Dec v) : π (x.chr (T.emb i (T.loc v.place g))) = χ (T.art (T.loc v.place g)) := by
    rw [T.artin_loc (T.mem_primes.1 m) g hg, hχ]
    by_cases w : Wild v
    · rw [(h.torus.chars H.p_mem).1.wild v w g hg]
      exact cj (up := !up v) ⟨fun i l o => by simp [(H.uni v).1 i l o], fun i => by simp [(H.uni v).2]⟩ _
    · have d := deep_of_mem deep m w
      obtain ⟨k, u, hk⟩ := H.exists_deep_flag deep h.torus (fun j => h.le (t_mem 𝒜 j)) h.order m d (hs v m d)
      rw [← (hk g hg).2]; exact cj u _
  refine Eq.trans ?_ (hχ g)
  obtain ⟨c, hc, rfl⟩ := T.exists_prod_loc a
  simp only [← e, map_prod, Units.coe_prod]
  exact Finset.prod_congr rfl fun v _ => loc v v.2 ⟨c v, (hc v).2⟩ (hc v).1

theorem above (hU : T.HasSplitArtinAndInjectiveUnits) (spans : (𝒜.P.map ((residue R).comp f)).Spans) : (𝒜.P.map f).Above x where
  t_mem j := h.le (t_mem 𝒜 j)
  span := span_of_spans spans
  wild v w g m i := ((h.torus.chars (isLocPt 𝒜).p_mem).1.wild v w g m i).symm
  tame v m w := (locPt 𝒜 le).exists_deep_flag deep h.torus (fun j => h.le (t_mem 𝒜 j)) h.order m (deep_of_mem deep m w) (hs v m (deep_of_mem deep m w))
  diag g i := (Ideal.Quotient.eq (I := maximalIdeal R)).1 <| Eq.symm <| chr_eq h le deep hs (residue R) i (fun y z => by
    have := congrFun₂ (map_orderMul (𝒜.P.map f).t (residue R) y z) i i
    rwa [show residue R ∘ (𝒜.P.map f).t = 0 from funext fun j => (residue_eq_zero_iff _).2 (h.le (t_mem 𝒜 j)), triangularAlgebraMul_zero_diag] at this) (hU.artin_section _)

end ArtinAllFields.EisensteinContinuation₃.InitialPoints₂
