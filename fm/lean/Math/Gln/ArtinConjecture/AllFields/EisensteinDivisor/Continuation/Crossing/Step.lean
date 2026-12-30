import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Crossing.Omega
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.CrossingDeformations
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)} {A B R R' : Type} [CommRing A] [IsCNL A] [CommRing B] [IsCNL B] [CommRing R] [CommRing R']
  {𝒜 : Base O (n + 1) b S} {z : Point 𝒜.A} {v : S.primes} {i : Fin (n + 2)} (deep : Deep v.1)

theorem links_of_jordan {z : Point R} {P : GPt F n R} {i} (l : m + 2 ≤ n + 1) (J : (P.map z.f).Jordan v i)
    (e : z.f (P.χ i (frob v.1)) = z.f (P.χ ((Fin.last _).castLE l) (frob v.1))) [IsLocalRing R'] {f : R →+* R'} (le : ∀ a, residue R' (f a) = 0 → z.f a = 0)
    {X : Mat (m + 1) R'} (eX : ∀ a c, X a c = f ((P.x (frob v.1)).y (a.castLE l) (c.castLE l))) :
    Links (residue R') (block X) (X ·.castSucc (.last _)) ∧ Links (residue R') (block X)ᵀ (X (.last _) ·.castSucc) := by
  let U : Mat n R := of fun a c => (P.x (frob v.1)).y a c - if a = c then P.χ ((Fin.last _).castLE l) (frob v.1) else 0
  have map {X : Mat m R} {β X' β'} (h : Links z.f X β) (e : X' = X.map f) (e' : β' = f ∘ β) : Links (residue R') X' β' := by
    subst e e'; exact h.of_le (y := ⟨(residue R').comp f⟩) le
  refine ⟨map (links_of_rank z.f U l (.trans (congrArg _ ?_) (J true)) (by simp [U, GPt.χ])) ?_ ?_,
    map (links_of_rank z.f Uᵀ l (.trans (congrArg _ ?_) ((rank_transpose _).trans (J false))) (by simp [U, GPt.χ])) ?_ ?_⟩
  iterate 2
    · ext a c
      obtain h | rfl | h := lt_trichotomy a c
      · simp [toMat_apply, wt_zero, U, Out, h.ne, h.ne', h.not_gt]
      · simp [toMat_apply, U, Out, e]
      · simp [toMat_apply, wt_zero, U, Out, h.ne, h.ne', h]
    · ext a c; simp [block, eX, U, one_apply, apply_ite f, eq_comm (a := a), GPt.χ]
    · ext a; simp [eX, U, Fin.ext_iff, a.2.ne, a.2.ne']

include deep

theorem L_mem {σ : Spot Th S j} (fam : σ.Family b) (lt : i < j.succ) {I : Ideal σ.Λ} (pr : I.IsPrime) (np : (p : σ.Λ) ∉ I)
    (le : (σ.coll v i).map σ.π ≤ I) : σ.eis.L ∈ I ∧ σ.eis.L' ∈ I := by
  obtain ⟨R, _, _, q, rfl⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (q : σ.Λ →+* R), RingHom.ker q = I := ⟨_, _, inferInstance, _, I.mk_ker⟩
  obtain ⟨e, ne, H⟩ := exists_eigen fam.pt fam.std ((fam.torus.map q).chars fam.pt.2).1 deep ⟨i, lt⟩
  have dec : {tau v.1, frob v.1} ⊆ (Dec v.1 : Set F.G) := Set.pair_subset (tau_mem deep.not_wild) (frob_mem _)
  have fix (g) (m : g ∈ ({tau v.1, frob v.1} : Set _)) : fam.M.map (q.comp fam.f) g *ᵥ e = e := by
    have z : q (gap σ v i g) = 0 := ContinuationLifting.coll_le.1 (Ideal.map_le_iff_le_comap.1 le) g (dec m)
    rw [gap_eq, map_sub, sub_eq_zero, PlainPoints.loc_top σ v.2 (dec m)] at z
    rw [M_map, smul_mulVec, show ((PlainPoints.pt fam).map q).mat g *ᵥ e = _ from H g m, Pt.coe_chr_map, PlainPoints.low_emb, smul_smul, Fin.castLE_mk, z, ← map_mul]; simp
  have a : σ.eis.L ∈ RingHom.ker q := (Ideal.map_le_iff_le_comap (f := fam.f) (K := RingHom.ker q)).2 (selIdeal_le fam.isRep deep (q.comp fam.f) ne fix) (fam.L_eq.le (Ideal.mem_span_singleton_self _))
  have c : σ.eis.L₁ ∈ RingHom.ker q := (Ideal.map_le_iff_le_comap (f := fam.f) (K := RingHom.ker q)).2 (selIdeal_le fam.isRep₁ deep (q.comp fam.f) ne fun g m => by
    show (fam.M₁ g).map (q.comp fam.f) *ᵥ e = e
    rw [fam.M₁_eq, show F.ε g = 1 from deep.2 ⟨dec m, g.2⟩, Units.val_one, map_one, one_smul]; exact fix g m) (fam.L₁_eq.le (Ideal.mem_span_singleton_self _))
  obtain ⟨k, -, hk⟩ := F.q_spec
  rw [Eis.L₁, Ideal.add_mem_iff_right _ a, σ.q_eq, hk, Nat.cast_pow] at c
  exact ⟨a, (pr.mem_or_mem c).resolve_left fun h => np (pr.mem_of_pow_mem _ h)⟩

namespace OmegaModPData
variable {𝒱 : View (Th := Th) S j 𝒜 z.ker} (o : OmegaModPData 𝒱)

theorem gap_dvd : o.h (gap 𝒱.σ v i (frob v.1)) ∣ o.h (gap 𝒱.σ v i (tau v.1)) := by
  rw [← Ideal.mem_span_singleton, gap_eq _ (tau _), map_sub, ← Ideal.Quotient.eq]
  refine congrArg Units.val (CollisionDescent.chr_loc_eq_of_rt_eq (i := i) (l := j.succ) 𝒜.isLocPt (o.torus.map (Ideal.Quotient.mk (.span {o.h (gap 𝒱.σ v i (frob v.1))})))
    v.2 deep ?_ (tau_mem deep.not_wild))
  rw [CollisionDescent.torusCoordinate_map, CollisionDescent.torusCoordinate_map, Ideal.Quotient.eq, gap_eq, map_sub]; exact Ideal.mem_span_singleton_self _

omit deep in
theorem exists_branch {y : Point (Y (n + 1) b S)} (h0 : I0 _ b S ≤ y.ker) (le : y.ker ≤ (z.comap 𝒜.ι).ker) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (r : o.R →+* R), Function.Surjective r ∧ (∀ a, r (o.f (𝒜.ι a)) = 0 ↔ a ∈ y.ker) ∧
      ∀ x, o.c x ∈ maximalIdeal _ → r x = 0 := by
  have down {R R' : Type} [CommRing R] [CommRing R'] {f : R →+* R'} (fl : f.Flat) (I : Ideal R) (J : Ideal R') [I.IsPrime] [J.IsPrime] (le : I ≤ J.comap f) :
      ∃ K ≤ J, K.IsPrime ∧ I = K.comap f := by
    algebraize [f]
    obtain ⟨K, a, c, e⟩ := J.exists_ideal_le_liesOver_of_le (p := I) (q := J.under R) le
    exact ⟨K, a, c, e.1⟩
  obtain ⟨I, l, _, eI⟩ := down 𝒜.flat y.ker z.ker le
  obtain ⟨g, eg, st⟩ := 𝒱.stalk
  have t : Ideal.span {𝒜.P.t (.last n)} ≤ I := I.span_singleton_le_iff_mem.2 <|
    eI.le (h0 (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun (Y0.t_eq (n := n + 1) (b := b) (S := S)) (.last n))))
  have := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans_le t)
  obtain ⟨K, -, _, eK⟩ := down st.flat (I.map (Ideal.Quotient.mk _)) (maximalIdeal _) (by rwa [Ideal.map_le_iff_le_comap, Ideal.comap_comap, eg, 𝒱.centre])
  obtain rfl : I = K.comap 𝒱.f := by rw [← eg, ← Ideal.comap_comap, ← eK, Ideal.comap_map_mk t]
  have l0 : 𝒜.AugmentationIdealModP.map 𝒱.f ≤ K := Ideal.map_le_iff_le_comap.2 (Ideal.map_le_iff_le_comap.2 (h0.trans eI.le))
  have lt := (ContinuationLifting.𝔱_le 𝒱).trans l0
  have := Ideal.map_isPrime_of_surjective o.onto (o.ker.trans_le lt)
  have iff {w} := Ideal.Quotient.eq_zero_iff_mem.trans (o.mem_map lt (w := w))
  exact ⟨o.R ⧸ K.map o.q, _, inferInstance, _, Ideal.Quotient.mk_surjective, fun a => eI ▸ iff,
    o.onto.forall.2 fun w m => iff.2 <| l0 <| (ContinuationLifting.comap_max 𝒱).le fun u => m (o.cq w ▸ u.map _)⟩

theorem turns (lt : i < j.succ) (h : (z.comap 𝒜.ι).Turns v i j.succ) : o.h (gap 𝒱.σ v i (frob v.1)) ≠ 0 ∧
    (∀ a : S.U₀, S.proj v a = 1 → (z.comap 𝒜.ι).pt.tripleAt S j a ≠ 0 → ∀ r, o.h (𝒱.σ.eis.dL a) = o.h (gap 𝒱.σ v i (frob v.1)) * r → IsUnit r) ∧
    ∃ a c : S.U₀, (∀ g ∈ Dec v.1, S.kummerClass a g = 0) ∧ (∀ g ∈ Dec v.1, S.kummerClass c g = 0) ∧ ∀ r, o.h (𝒱.σ.eis.dL a) * o.h (𝒱.σ.eis.der c 𝒱.σ.eis.L') -
      o.h (𝒱.σ.eis.dL c) * o.h (𝒱.σ.eis.der a 𝒱.σ.eis.L') = o.h (gap 𝒱.σ v i (frob v.1)) ^ 2 * r → IsUnit r := by
  obtain ⟨y, seed, le, A, η, m, η', m', van, B⟩ := h j rfl
  obtain ⟨R, _, _, q, onto, ker, kill⟩ := o.exists_branch seed.le le
  have := IsLocalRing.of_surjective' q onto
  have lq := IsLocalHom.of_surjective q onto
  have hU := 𝒱.fam.hypU
  have hp : (p : R) = 0 := by rw [← map_natCast q, o.p_zero, map_zero]
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  have ord (w m d i) : CollisionDescent.rt (o.x.map q) w i = q (o.f (𝒜.P.χ i (frob w))) := (RingHom.sub_mem_ker_iff q).1 (kill _ (o.order w m d i))
  have t (l) : q.comp o.f (𝒜.P.t l) = 0 := kill _ (o.above.t_mem l)
  obtain ⟨φ, mk, rat⟩ : ∃ φ : Y0 (n + 1) b S →+* R, (∀ a, φ (Ideal.Quotient.mk _ a) = q (o.f (𝒜.ι a))) ∧ ∀ i l, Sheet.rat (o.x.map q) i l = φ.comp (Y0.ratio b S i l) :=
    ⟨_, by exact fun _ => rfl, rat_eq 𝒱.σ.deep hU (φ := 𝒜.ι) 𝒜.isLocPt (o.torus.map q) ord (fun a m => (ker a).2 (seed.le m)) t⟩
  have k0 : y.specialFibrePrime ≤ RingHom.ker φ := Ideal.map_le_iff_le_comap.2 fun a m => (mk a).trans ((ker a).2 m)
  have eY : q (o.h (gap 𝒱.σ v i (frob v.1))) = φ ((Y0.chars _ b S i (frob v.1)).1 - Y0.chars _ b S j.succ (frob v.1)) := by
    rw [gap_eq, map_sub, map_sub, map_sub, Y0.coe_chars, Y0.coe_chars, mk, mk]; exact congrArg₂ _ (ord v v.2 deep i) (ord v v.2 deep j.succ)
  generalize o.h (gap 𝒱.σ v i (frob v.1)) = G at eY ⊢
  have ne : q G ≠ 0 := fun e => by
    rw [eY, Y0.coe_chars, Y0.coe_chars, ← map_sub, mk, ker] at e
    exact lt.ne (ContinuationLifting.eq_of_apart seed.le (seed.apart v v.2) (collides_of_frob seed.le deep ((RingHom.sub_mem_ker_iff y.f).1 e)))
  have dY : φ (Y0.gap b S v i j.succ) ∣ q G := eY ▸ map_dvd φ ⟨Y0.chars _ b S j.succ (frob v.1), by
    rw [Y0.gap, map_sub, map_one, (Gap.ratio_spec b S i j.succ).2, GPt.ratio, map_mul, ← Y0.coe_chars, ← Y0.coe_chars, map_inv, sub_mul, Units.inv_mul_cancel_right, one_mul]⟩
  have unit {f} (k : ℕ) (h : (z.comap 𝒜.ι).DvdOn y f (Y0.gap b S v i j.succ ^ k)) {x} (d : q x ∣ φ f) (r) (e : x = G ^ k * r) : IsUnit r := by
    obtain ⟨s, ns, w, h⟩ := h
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    have u : IsUnit (o.f (𝒜.ι s)) := (residue_ne_zero_iff_isUnit _).1 fun e => ns (Ideal.mem_map_of_mem _ (o.residue_eq.1 e))
    have h := (RingHom.sub_mem_ker_iff φ).1 (k0 h)
    rw [map_mul, map_mul, mk, map_pow] at h
    refine lq.1 _ <| isUnit_of_dvd_one <| (mul_dvd_mul_iff_left (pow_ne_zero k ne)).1 ?_
    simpa only [e, map_mul, map_pow, mul_one] using (d.trans ((u.map q).dvd_mul_left.1 ⟨_, h⟩)).trans (pow_dvd_pow_of_dvd dY k)
  have link := InitialPoints₂.link_of_mem seed.seed j.castSucc_lt_succ (seed.chain _ _ rfl)
  obtain ⟨c, c', dc, D⟩ := derivs 𝒱.σ (q.comp o.h) hp (x := o.x.map q) rfl (fun i => Fld.Lev.IU_le_ker_iff.2 fun a m => Units.ext <|
    (CollisionDescent.chr_sum 𝒜.isLocPt 𝒱.σ.deep t (o.torus.map q) ord i (a := a) (g := 1) (by rw [map_one]; exact m)).trans (by simp [GPt.χ, 𝒜.isLocPt.one]))
    (rat _ _).symm (k0 link.zeta_mem) (k0 link.zeta'_mem)
  replace dc : c ∣ φ (Y0.cofactor b S j) := by simpa only [rat, Y0.cofactor, map_prod, RingHom.comp_apply] using dc
  obtain ⟨ℓ, eℓ⟩ : ∃ ℓ : Pt ℤ_[p] S.LevelClassGroup R, ∀ μ, φ (Y0.ratio b S j.castSucc j.succ μ) = ℓ μ := ⟨φ.comp _, fun _ => rfl⟩
  simp only [RingHom.comp_apply, eℓ] at D
  obtain ⟨a₁, h₁⟩ := SelmerMatrixPencil.exists_unit hU m
  obtain ⟨a₂, h₂⟩ := SelmerMatrixPencil.exists_unit hU m'
  refine ⟨ne_zero_of_map ne, fun a one n r e => unit 1 ((pow_one (Y0.gap b S v i j.succ)).symm ▸ A a a.2 (fun _ => one) n) ?_ r (e.trans (by rw [pow_one])), a₁, a₂,
    fun g m => by rw [h₁, (van g m).1, map_zero], fun g m => by rw [h₂, (van g m).2, map_zero], unit 2 B ?_⟩
  · obtain ⟨ξ, m, e⟩ := SelmerMatrixPencil.exists_lift hU a
    have := Fld.Lev.der_toZMod (ℓ.taylor S.zeta) m
    rw [hp, zero_dvd_iff, sub_eq_zero, show _ ∘ ξ = _ from funext e] at this
    rw [(D a ξ m fun g => (e g).symm).1, map_mul, eℓ, Fld.Lev.apply_zetaMul (Fld.Lev.isFn_of_mem m), Fld.Lev.apply_zetaMul (Fld.Lev.isFn_val (BaseChange₃.isKummer_kummerClass_of_hypU hU a.2.1).1)]
    exact mul_dvd_mul dc this.symm.dvd
  rw [map_mul φ, map_pow, eℓ]
  refine (dvd_of_eq ?_).trans (mul_dvd_mul_right (pow_dvd_pow_of_dvd dc 2) _)
  simp only [wronskian, map_sub, map_mul, D _ _ m h₁, D _ _ m' h₂]; ring

theorem exists_dL_notMem_collision (H : Imports F Th n) (sp : (z.comap 𝒜.ι).Special {v.1} i j.succ) (jordan : (z.comap 𝒜.ι).pt.Jordan v i)
    (eq : (z.comap 𝒜.ι).pt.χ i (frob v.1) = (z.comap 𝒜.ι).pt.χ j.succ (frob v.1)) {γ} (tr : 𝒱.fam.IsTriple 𝒱.e.ψ γ) {a : S.U₀} (one : S.proj v a = 1)
    (dvd : o.h (𝒱.σ.eis.dL a) ∣ o.h (gap 𝒱.σ v i (frob v.1))) {y : Ideal o.R} [y.IsPrime] (ty : ∀ l : Fin j, o.f (𝒜.P.t (l.castLE j.2.le)) ∉ y) :
    ∃ a, o.h (𝒱.σ.eis.dL a) ∉ y := by
  have le : j.1 + 1 + 1 ≤ n + 2 := by omega
  obtain ⟨B, _, _, g, k, x, inj, _, lx, ek, ex⟩ := exists_factor 𝒜.isLocPt o.torus
  have t0 (l) (h : j ≤ l) : k (𝒜.P.t l) = 0 := inj (by rw [← RingHom.comp_apply, ek, o.t_zero h, map_zero])
  obtain ⟨Q, hQ, cut⟩ := exists_cut (𝒜.isLocPt.map k) (m := j + 1) j.2 fun l h => t0 l (by omega)
  have z0 : Q.t (.last _) = 0 := (cut.t _).trans (t0 j le_rfl)
  replace cut : Cut le (Q.map g) (𝒜.P.map o.f) := ek ▸ cut.map g
  have cut' : Cut le (Q.map (o.c.comp g)) (𝒜.P.map (o.c.comp o.f)) := cut.map o.c
  have ab := cut'.above (fun v => EisensteinLadder.Lo.uni_map (𝒜.isLocPt.uni v) _) o.above
  have sep (w m d) : (Q.map (o.c.comp g)).Sep w := cut'.sep <| o.f_map ▸ fun a c ne => by simpa [GPt.χ] using (sep_gen 𝒱 w m d ne).map o.k
  have good := 𝒱.e.good H.one
  rw [← maximalIdeal_comap o.g, Ideal.comap_comap, o.gψ] at good
  replace tr := o.gψ ▸ tr.map o.g
  have ch := chain_head 𝒱
  rw [← Pt.centre_map _ o.k, ← Pt.map_pull, ← o.x_map] at ch
  have cr := cross H tr good ch lx (f := o.c.comp g) (congrArg (Pt.map · o.c) ex) hQ z0 ab sep a
  obtain ⟨u, hu⟩ := tr.mod_p good
  simp only [show (p : o.C) = 0 by rw [← map_natCast o.c, o.p_zero, map_zero], zero_dvd_iff, sub_eq_zero] at hu
  simp only [hu, mul_assoc, Units.mul_right_inj] at cr
  obtain ⟨l1, l2⟩ := links_of_jordan (z := z) (P := 𝒜.P) le jordan eq (f := o.f) (fun _ => o.residue_eq.1) (cut.y (frob v.1))
  refine exists_notMem o.p_zero o.inj hQ z0 𝒱.σ.deep deep 𝒱.fam.hypU sp.l1 (f := g) rfl (fun l => cut.t l ▸ o.t_mem _)
    (fun w ne d => cut.sep (o.sep sp w.2 d (by simpa using ne))) (fun w m d => isUnit_quot ab.t_mem (χ_inv hQ z0 _ _) (sep w m d)) (i := ⟨i, sp.lt⟩) rfl
    (fun c => ?_) l1 l2 (d := fun a => o.h (𝒱.σ.eis.dL a)) one (fun a => cr a) (dvd.trans ?_) fun l => by rw [Fin.init, cut.t]; exact ty l
  · simp only [block, Matrix.sub_apply, submatrix_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, cut.y]
    refine (o.residue_χ (a := c.castLE PlainPoints.lle) (c := j.succ)).trans ⟨fun e => Fin.ext ?_, by rintro rfl; exact eq⟩
    exact Fin.val_eq_of_eq (n := n + 2) (ContinuationLifting.mild_only sp.toMild v.2 (PlainPoints.castLE_lt_succ c).ne (collides_of_frob sp.le deep e)).2
  have uni (v) := EisensteinLadder.Lo.uni_map (hQ.uni v) (o.c.comp g)
  have tc := (cut_trunc (b := b) z0).map (o.c.comp g)
  have cp := above_charpoly (tc.above uni ab) v.2 deep.not_wild (frob_mem _)
  have la := above_loc ab uni (.id _) (i := .last _) (fun l e => tc.zero l (by dsimp at e; omega)) v.2 (frob_mem _)
  simp only [Pt.chr_pull, Sh.head_emb le, Sh.head_emb (Nat.le_succ _), Pt.coe_chr_map, RingHom.id_apply] at cp la
  have la : CollisionDescent.rt o.x v j.succ = ((Q.map g).x (frob v.1)).y (.last _) (.last _) := o.inj la
  have cp : (((Q.map g).trunc b).mat (frob v.1)).charpoly = ∏ c : Fin (j + 1), (.X - .C (CollisionDescent.rt o.x v (c.castLE PlainPoints.lle))) :=
    Polynomial.map_injective _ o.inj <| by
      rw [← charpoly_map, ← GPt.mat_map, GPt.trunc_map]
      simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; exact cp
  rw [toMat_block, ← la, ← neg_sub, det_neg, smul_one_eq_diagonal, ← scalar_apply, ← eval_charpoly, show charpoly (toMat (Fin.init (Q.map g).t) (InitialPoints₂.top _)) = _ from cp, Polynomial.eval_prod]
  refine dvd_mul_of_dvd_right (.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨i, sp.lt⟩))) _
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, dvd_sub_comm, gap_eq, map_sub]; rfl

end OmegaModPData
end ArtinAllFields.EisensteinContinuation₃.CrossingDeformations
