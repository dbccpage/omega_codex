import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.Zero
noncomputable section
namespace ArtinAllFields.EisensteinLadder.FlagFilling
open ArtinSoluble Gal IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O A R R' : Type} [CommRing O] [IsCoef p O] [CommRing A]
  [CommRing R] [IsLocalRing R] [Algebra A R] [CommRing R'] [IsLocalRing R'] [Algebra A R'] {n : ℕ} {S : F.Lev}
  {x x' : Pt O (S.Tor (n + 1)) R} {γ : Fin (n + 1) → Fin (n + 1) → F.G} {w : Bool → S.primes}
  [CA.IsCNL A] [IsArtinianRing R] {D D' : Dat S n R}

theorem ext_zero {k : Type} [Field k] [Algebra A k] (hp : (p : k) = 0) (hU : S.HasSplitArtinAndInjectiveUnits) (χ : F.G →* k) (cχ : IsCont A χ) (d : F.G → k)
    (θ : S.H → k) (mul : IsExt χ χ d) (c : IsCont A d) (u : ∀ g ∈ inertiaOff F.G S.set, d g = 0) (add : ∀ a b, θ (a * b) = θ a + θ b)
    (l : ∀ v : S.primes, ∀ g ∈ Dec v.1, d g = χ g * θ (S.loc v.1.place g)) (z : ∀ c, θ (S.sec c) = 0) : (∀ g, d g = 0) ∧ ∀ a, θ a = 0 := by
  have ne (g) : χ g ≠ 0 := ((Group.isUnit g).map χ).ne_zero
  obtain ⟨φ, (hφ : ∀ g, _ = Multiplicative.ofAdd (χ g⁻¹ * d g))⟩ := exists_desc F.K.isClosed (T := S.set) (m := 1)
    (.mk' (fun g => Multiplicative.ofAdd (χ g⁻¹ * d g)) fun g h => congrArg Multiplicative.ofAdd (by
      have := ne g; have := ne h
      simp only [map_inv, map_mul, mul g h, toAdd_ofAdd]; field_simp; ring))
    ((cχ.comp continuous_inv).mul c).isClosed_zero (fun g => show p ^ 1 • (χ g⁻¹ * d g) = 0 by simp [hp])
    fun g m => show χ g⁻¹ * d g = 0 by simp [u g m]
  have e : ∀ a, φ (S.art a) = .ofAdd (θ a) := FlagFilling.hom_ext (f := φ.comp S.art.toMonoidHom) (f' := .mk' (fun a => .ofAdd (θ a)) add)
    fun v g m => show φ (S.art _) = .ofAdd (θ _) by rw [S.artin_loc (S.mem_primes.1 v.2) g m, hφ, l v g m, map_inv, inv_mul_cancel_left₀ (ne g)]
  have o (c) : φ c = 1 := by rw [← hU.artin_section c, e, z]; rfl
  exact ⟨fun g => (mul_eq_zero (M₀ := k).1 ((hφ g).symm.trans (o _))).resolve_left (ne _), fun a => (e a).symm.trans (o _)⟩

section Socle
variable (h : IsDef A x γ D) (h' : IsDef A x γ D') (N : Normal γ w D) (N' : Normal γ w D') {ι : ResidueField R →ₗ[R] R}
  (inj : Function.Injective ι) {B : Type} [CommRing B] {f : R →+* B} (ker : ∀ a b, f a = f b → ∃ c, ι c = a - b) (e : D.map f = D'.map f)
include h h' ker e

theorem socle_t : D'.t = D.t := by
  ext j
  obtain ⟨a, -, ha⟩ := h.seed.seed.exists_isT h.seed.large j.succ
  obtain ⟨c, hc⟩ := ker (D.θ a j) (D'.θ a j) congr(($e).θ a j)
  have k := ((Group.isUnit a).map (cut x j)).mul_left_cancel ((h.cut_mul j ha.1).trans (h'.cut_mul j ha.1).symm)
  have z := mul_socle ι (D.t j) c
  rw [(residue_eq_zero_iff _).2 (h.t_mem j), zero_mul, map_zero, hc] at z
  exact (h'.isUnit_θ ha).mul_right_cancel (by linear_combination k - z)

include N N' inj

theorem socle_y : (∀ g, (D'.x g).y = (D.x g).y) ∧ D'.k = D.k := by
  have et := socle_t h h' ker e
  have mat {a b : Mat n R} (e : a.map f = b.map f) : ∃ c : Mat n _, ∀ i l, ι (c i l) = a i l - b i l := by
    choose c h using fun i l => ker (a i l) (b i l) congr($e i l); exact ⟨c, h⟩
  choose y hy using fun g => @mat (D.x g).y (D'.x g).y congr((($e).x g).y)
  choose k hk using fun v => @mat (D.k v) (D'.k v) congr(($e).k v)
  choose b hb using fun v g => @mat (D.loc v g).y (D'.loc v g).y (by simpa only [Dat.loc_map, El.map_y] using congr((($e).loc v g).y))
  suffices z : ∀ i l, (∀ g, y g i l = 0) ∧ ∀ v, k v i l = 0 by
    simp only [z, map_zero, eq_comm (a := (0 : R)), sub_eq_zero] at hy hk
    exact ⟨fun g => (Matrix.ext (hy g)).symm, funext fun v => (Matrix.ext (hk v)).symm⟩
  have mul (g g' i l) : y (g * g') i l = triangularAlgebraMul 0 ((D.x g).y.map (residue R)) (y g') i l + triangularAlgebraMul 0 (y g) ((D'.x g').y.map (residue R)) i l :=
    inj (by rw [← omul_sub_omul_eq_socle h.t_mem ι (hy g) (hy g'), hy, h.mul, h'.mul, et]; rfl)
  have flag (v g i l) : triangularAlgebraMul 0 ((D.x g).y.map (residue R)) (k v) i l + triangularAlgebraMul 0 (y g) ((D'.k v).map (residue R)) i l =
      triangularAlgebraMul 0 ((D.k v).map (residue R)) (b v g) i l + triangularAlgebraMul 0 (k v) ((D'.loc v g).y.map (residue R)) i l :=
    inj (by rw [← omul_sub_omul_eq_socle h.t_mem ι (hy g) (hk v), ← omul_sub_omul_eq_socle h.t_mem ι (hk v) (hb v g), h.flag_y, ← et, h'.flag_y])
  have cont (i l) : IsCont A (y · i l) :=
    .of_injective (ι.restrictScalars A) inj (((h.cont.y i l).sub (h'.cont.y i l)).congr fun g => (hy g i l).symm)
  have unr (i l g) (m : g ∈ inertiaOff F.G S.set) : y g i l = 0 := inj (by simp [hy, h.unr g m, h'.unr g m])
  have k0 (v i) : k v i i = 0 := inj (by simp [hk, (h.uni v).2, (h'.uni v).2])
  have b0 {v : S.primes} {g} (m : g ∈ Dec v.1) (i) : b v g i i = 0 := inj (by simp [hb, (h.loc v g m).2, (h'.loc v g m).2])
  have b1 {v : S.primes} {g} (m : g ∈ Dec v.1) {i l} (o : Out (sd v.1) i l) : b v g i l = 0 :=
    inj (by simp [hb, (h.loc v g m).1 i l o, (h'.loc v g m).1 i l o])
  have y0 (i) : ∀ g, y g i i = 0 := (ext_zero (p_res h.seed) (BaseChange₃.hypU_of_full h.seed.large.toFull) _ (isCont_gchr_of_artinian (p_mem h.res.seed) h.res.top i)
    (y · i i) 0 (fun g g' => by simp [mul, omul_zero_diag₂, h.res_diag, h'.res_diag]) (cont i i) (unr i i) (by simp)
    (fun v g m => by simpa [omul_zero_diag₂, k0, b0 m, (h'.uni v).2] using flag v g i i) fun _ => rfl).1
  intro i l
  induction hd : (i.1 - l.1) + (l.1 - i.1) using Nat.strong_induction_on generalizing i l with | _ d ih
  obtain rfl | ne := eq_or_ne i l
  · exact ⟨y0 i, (k0 · i)⟩
  have L {m} (a : Btw i m l) := ih _ (by unfold Btw at a; omega) i m rfl
  have M {m} (a : Btw i m l) := ih _ (by unfold Btw at a; omega) m l rfl
  have split {v : S.primes} (o : Out (sd v.1) i l) (g) (m : g ∈ Dec v.1) :
      y g i l = -k v i l * (globalCharacterAt (x.map (residue R)) i g - globalCharacterAt (x.map (residue R)) l g) := by
    have := flag v g i l
    rw [omul_zero_of_ne ne fun _ a => by rw [(M a).2, mul_zero], omul_zero_of_ne ne fun _ a => by rw [(L a).1, zero_mul],
      omul_zero_of_ne ne fun _ a => by rw [b1 m (by unfold Btw Out at *; split_ifs at o ⊢ <;> omega), mul_zero],
      omul_zero_of_ne ne fun _ a => by rw [(L a).2, zero_mul]] at this
    simp only [Matrix.map_apply, k0, y0, b0 m, b1 m o, h.res_diag, (h'.uni v).2, (h'.loc v g m).2, h.residue_ch_eq_globalCharacterAt m, map_one] at this
    linear_combination this
  have sel : IsSel A (x.map (residue R)) i l (y · i l) := by
    refine ⟨fun g g' => (mul ..).trans ?_, cont i l, unr i l, fun v c o =>
      ⟨_, split (v := ⟨v, S.mem_primes.2 (S.isLevel.2 c)⟩) (by rwa [sd, if_pos c])⟩⟩
    rw [omul_zero_of_ne ne fun _ a => by rw [(M a).1, mul_zero], omul_zero_of_ne ne fun _ a => by rw [(L a).1, zero_mul]]
    simp [y0, h.res_diag, h'.res_diag]
  obtain ⟨c, hc⟩ : ∃ c, ∀ g, y g i l = c * (globalCharacterAt (x.map (residue R)) i g - globalCharacterAt (x.map (residue R)) l g) := by
    refine (em (Adj i l)).elim (fun adj => ?_) (sel.far h.res.seed h.res.top ne)
    obtain ⟨b₀, line⟩ := exists_line h.res.seed h.res.top adj
    obtain ⟨a, c, e₁⟩ := line _ sel
    obtain ⟨a', c', e₂⟩ := line _ (h.res.isSel (res_t h.t_mem) adj)
    obtain ⟨o, u⟩ := h.res.arrow i l adj
    have z : y (γ i l) i l = 0 := inj (by simp [hy, N.y i l adj, N'.y i l adj])
    simp only [e₁, e₂, globalCharacterAt_apply, o, map_one, sub_self, mul_zero, add_zero] at z u
    exact ⟨c, fun g => by rw [e₁, (mul_eq_zero.1 z).resolve_right (right_ne_zero_of_mul u.ne_zero), zero_mul, zero_add]⟩
  have kc {v : S.primes} (o : Out (sd v.1) i l) : c = -k v i l :=
    let ⟨g, m, u⟩ := exists_sep h.res.seed v.2 ne; u.mul_right_cancel ((hc g).symm.trans (split o g m))
  have out (s) : Out s i l ∨ Out (!s) i l := by cases s <;> simp [Out, ne, ne.symm]
  obtain ⟨s, o⟩ : ∃ s, Out s i l := (out true).elim (⟨_, ·⟩) (⟨_, ·⟩)
  obtain rfl : c = 0 := (kc (v := w s) (by rwa [N.side])).trans (inj (by simp [hk, N.k, N'.k]))
  exact ⟨by simp [hc], fun v => (out (sd v.1)).elim (fun o => zero_eq_neg.1 (kc o)) fun o =>
    inj (by simp [hk, (h.uni v).1 i l o, (h'.uni v).1 i l o])⟩

theorem socle_eq : D = D' := by
  have et := socle_t h h' ker e
  obtain ⟨ey, ek⟩ := socle_y h h' N N' inj ker e
  suffices z : ∀ j, (∀ g, (D.x g).e j = (D'.x g).e j) ∧ ∀ a, D.θ a j = D'.θ a j from
    Dat.ext et.symm (funext fun g => El.ext (ey g).symm (funext fun j => (z j).1 g)) ek.symm (funext₂ fun a j => (z j).2 a)
  intro j
  choose d hd using fun g => ker ((D.x g).e j) ((D'.x g).e j) congr((($e).x g).e j)
  choose θ hθ using fun a => ker (D.θ a j) (D'.θ a j) congr(($e).θ a j)
  have z {c r} (e : ι c = r) : D.t j * r = 0 := by rw [← e, ← mul_socle, (residue_eq_zero_iff _).2 (h.t_mem j), zero_mul, map_zero]
  obtain ⟨χ, hχ⟩ : ∃ χ : F.G →* ResidueField R, ∀ g, aft j (globalCharacterAt (x.map (residue R)) · g) = χ g :=
    ⟨∏ i : Fin (n + 1) with j.1 < i.1, globalCharacterAt (x.map (residue R)) i, by simp [aft]⟩
  refine (ext_zero (A := A) (p_res h.seed) (BaseChange₃.hypU_of_full h.seed.large.toFull) χ
    ((IsCont.prod _ fun i _ => isCont_gchr_of_artinian (p_mem h.res.seed) h.res.top i).congr hχ) d θ (fun g g' => inj ?_)
    (.of_injective (ι.restrictScalars A) inj (((h.cont.e j).sub (h'.cont.e j)).congr fun g => (hd g).symm))
    (fun g m => inj (by simp [hd, h.unr g m, h'.unr g m])) (fun a b => inj ?_) (fun v g m => inj ?_)
    fun c => inj (by simp [hθ, N.θ, N'.θ])).imp (fun k g => by rw [← sub_eq_zero, ← hd, k, map_zero])
      fun k a => by rw [← sub_eq_zero, ← hθ, k, map_zero]
  · have this (g) : χ g = residue R (minor D.t j (D.x g).y) := by simp only [res_minor h.t_mem, h.res_diag, hχ]
    simp only [this, mul_comm (d g), map_add, mul_socle, hd, h.mul, h'.mul, groupLaw₂, ey, et]
    linear_combination -(D.x g).e j * z (hd g') - (D'.x g').e j * z (hd g)
  · simp only [map_add, hθ, h.θ_mul, h'.θ_mul, et]
    linear_combination -D.θ a j * z (hθ b) - D'.θ b j * z (hθ a)
  · have : χ g = residue R (aft j (ch x · (S.loc v.1.place g))) := by simp only [← hχ, aft, map_prod, h.residue_ch_eq_globalCharacterAt m]
    have k := h'.flag_e v g j
    rw [show (D'.loc v g).y = (D.loc v g).y by simp only [Dat.loc, unipotentConj, groupMul_y_eq_algebraMul, ey, et, ek], ey, et, ek] at k
    rw [this, mul_socle, hd, hθ]
    linear_combination h.flag_e v g j - k + (h.loc v g m).e j - (h'.loc v g m).e j

end Socle

theorem local_quot {I : Ideal R} (h : I ≠ ⊤) : IsLocalRing (R ⧸ I) ∧ IsLocalHom (Ideal.Quotient.mk I) :=
  have := Ideal.Quotient.nontrivial_iff.2 h
  ⟨.of_surjective' _ Ideal.Quotient.mk_surjective, .of_surjective _ Ideal.Quotient.mk_surjective⟩

theorem IsDef.unique (h : IsDef A x γ D) (h' : IsDef A x γ D') (N : Normal γ w D) (N' : Normal γ w D') : D = D' := by
  have soc (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] : ∃ ι : ResidueField R →ₗ[R] R, Function.Injective ι := by
    obtain ⟨I, a⟩ := associatedPrimes.nonempty R R
    obtain ⟨_, k⟩ := (isAssociatedPrime_iff_exists_injective_linearMap _ _).1 a
    obtain rfl := eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime I)
    exact k
  suffices k : ∀ I : Ideal R, D.map (Ideal.Quotient.mk I) = D'.map (Ideal.Quotient.mk I) from
    let ⟨ι, inj⟩ := soc R
    socle_eq h h' N N' inj (fun a b e => ⟨0, ι.map_zero.trans (Eq.symm (Ideal.mem_bot.1 (Ideal.Quotient.eq.1 e)))⟩) (k ⊥)
  intro I
  induction I using WellFoundedGT.induction with | _ I ih
  obtain rfl | ne := eq_or_ne I ⊤
  · ext <;> exact Ideal.Quotient.eq.2 trivial
  obtain ⟨_, _⟩ := local_quot ne
  obtain ⟨ι, inj⟩ := soc (R ⧸ I)
  have le : I ≤ Ideal.comap (Ideal.Quotient.mk I) ι.range := fun a m => ⟨0, ι.map_zero.trans (Ideal.Quotient.eq_zero_iff_mem.2 m).symm⟩
  refine socle_eq (h.map (Ideal.Quotient.mk I) fun _ => rfl) (h'.map _ fun _ => rfl) (N.map _) (N'.map _) inj (f := Ideal.Quotient.factor le) ?_
    (ih _ (le.lt_of_not_ge fun k => ?_))
  · rintro ⟨a⟩ ⟨b⟩ e; exact (Ideal.Quotient.eq (x := a) (y := b)).1 e
  · obtain ⟨a, e⟩ := Ideal.Quotient.mk_surjective (ι 1)
    exact one_ne_zero (@inj 1 0 (by rw [← e, map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 (k ⟨1, e.symm⟩)))

end ArtinAllFields.EisensteinLadder.FlagFilling
