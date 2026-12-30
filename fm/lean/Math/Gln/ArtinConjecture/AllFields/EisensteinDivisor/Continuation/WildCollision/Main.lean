import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Preliminaries
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.FlagVector
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.SectionFive.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Basic
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)}
  {R : Type} [CommRing R]
open Fld.Lev

section
variable {t : Fin (n + 1) → R} {x : R} (co : IsCoord (Matrix.vecCons x (Fin.init t))) (h0 : t (.last n) = 0)
include co h0

theorem faces (s : Set (Fin (n + 1))) : (Ideal.span (t '' s)).IsPrime ∧ x ∉ Ideal.span (t '' s) ∧ ∀ i ≠ .last n, i ∉ s → t i ∉ Ideal.span (t '' s) := by
  have := co.1
  have e : Ideal.span (t '' s) = Ideal.span (Matrix.vecCons x (Fin.init t) '' (Fin.succ '' (Fin.castSucc ⁻¹' s))) := eq_of_forall_ge_iff fun K => by
    simp only [Ideal.span_le, Set.image_subset_iff]
    exact Fin.forall_fin_succ'.trans (and_iff_left (by simp [h0]))
  rw [e]
  exact ⟨Box.frame_prime co.isFrame _, Box.frame_notMem co.isFrame (i := 0) (by simp),
    Fin.lastCases (by simp) fun i _ h => Box.frame_notMem co.isFrame (i := i.succ) (by simpa)⟩

theorem exists_tangent [IsLocalRing R] {i} (ne : i ≠ .last n) : ∃ K, maximalIdeal R ^ 2 ≤ K ∧ x ∈ K ∧ (∀ l ≠ i, t l ∈ K) ∧ t i ∉ K := by
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 ne
  refine ⟨(ideal fun k => (if i.succ = k then 0 else 1) * Matrix.vecCons x (Fin.init t) k) ⊔ _, le_sup_right, Ideal.mem_sup_left (Ideal.subset_span ⟨0, by simp⟩),
    Fin.lastCases (by simp [h0]) fun l h => Ideal.mem_sup_left (Ideal.subset_span ⟨l.succ, by simp [(ne_of_apply_ne _ h).symm, Fin.init]⟩), fun m => ?_⟩
  obtain ⟨_, a, y, hy, e⟩ := Submodule.mem_sup.1 m
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 a
  rw [eq_sub_of_add_eq' e] at hy
  refine co.2.2 (fun k => (if i.succ = k then 1 else 0) - c k * if i.succ = k then 0 else 1) ?_ i.succ (by simp)
  simpa [sub_mul, Fin.init] using hy

theorem off (P : Th.ComplexesTheorems) {σ : Spot Th S j} (e : σ.Seed) {g : σ.B →+* R} {v} (cuts : Cuts v (σ.δ.map g) t) {𝔓 : Ideal σ.B} (pr : 𝔓.IsPrime)
    (ker : RingHom.ker e.φ ≤ 𝔓) (le : ∀ x ∈ 𝔓, g x = 0) {a} (ha : a ∈ S.U) (ne : σ.u (.last _) a ∉ 𝔓) : σ.Off (n + 2) 𝔓 := fun h => by
  rw [Sh.head_self] at h
  obtain ⟨I, yes, no, m⟩ := exists_fam h
  have k := mem_iff_chr.1 (m a ha)
  rw [← Fintype.prod_ite_mem, Fin.prod_univ_castSucc] at k
  rw [Fin.exists_fin_succ'] at yes no
  rw [Spot.u, mem_iff_chr] at ne
  by_cases a₁ : ∃ i : Fin (n + 1), i.castSucc ∈ I
  swap; · exact ne (by simpa [not_exists.1 a₁, yes.resolve_left a₁] using k)
  by_cases a₂ : ∃ i : Fin (n + 1), i.castSucc ∉ I
  · obtain ⟨i, sep⟩ := exists_sep (P := (·.castSucc ∈ I)) a₁.choose_spec a₂.choose_spec
    refine (faces co h0 {i.castSucc}ᶜ).2.2 _ i.castSucc_ne_last (by simp) (cuts.t_mem (I := I) sep (fun l h => Ideal.subset_span ⟨l, h, rfl⟩) fun a h => ?_)
    rw [Pt.coe_chr_map, ← g.map_one, ← map_sub, le _ (m a h)]; exact zero_mem _
  · have c : (σ.δ.chr (∏ i, S.emb i a) : σ.B) - 1 ∈ 𝔓 := ker (by
      rw [show ∏ i : Fin (n + 2), S.emb i a = fun _ => a from Finset.univ_prod_mulSingle fun _ => a, RingHom.mem_ker, map_sub, map_one]
      exact e.sheet.on.eq_bot.le (P.le_sheet σ.large e.sheet.on.near (Ideal.mem_sup_left ((P.atLevel σ.large _).central _ e.sheet.on.near a ha))))
    simp only [not_exists_not.1 a₂, no.resolve_left a₂, if_true, if_false, mul_one] at k
    rw [mem_iff_chr, Fin.prod_univ_castSucc, map_mul, k, one_mul] at c
    exact ne c
end

theorem tripleAt_congr {k k' : Type} [Field k] [Field k'] (P : GPt F n R) {f : R →+* k} {g : R →+* k'} (e : RingHom.ker f = RingHom.ker g) (i a) :
    (P.map f).tripleAt S i a = 0 ↔ (P.map g).tripleAt S i a = 0 := by
  have key {k : Type} [Field k] {f : R →+* k} {I : Ideal R} [I.IsPrime] (e : RingHom.ker f = I) :
      (P.map f).tripleAt S i a = 0 ↔ (P.map (algebraMap R I.ResidueField)).tripleAt S i a = 0 := by
    obtain ⟨l, rfl⟩ : ∃ l : I.ResidueField →+* k, l.comp (algebraMap R _) = f :=
      have u : I.primeCompl ≤ (IsUnit.submonoid k).comap f := fun _ h => Ne.isUnit fun z => h (e.le z)
      ⟨Ideal.ResidueField.lift I f e.ge u, RingHom.ext (Ideal.ResidueField.lift_algebraMap I f e.ge u)⟩
    change ((P.map (algebraMap R _)).map l).tripleAt S i a = 0 ↔ _
    generalize P.map (algebraMap R I.ResidueField) = Q
    rw [← map_eq_zero l]
    refine Eq.congr_left ?_
    simp only [GPt.tripleAt, GPt.loc_map, GPt.entry, GPt.ratio, map_sum, map_sub, map_div₀, map_mul, apply_ite l, map_zero, map_one, map_minor, map_comp_zero]
    rfl
  have := RingHom.ker_isPrime g
  exact (key e).trans (key rfl).symm

section
variable {𝒜 : Base O (n + 1) b S} {z : Point 𝒜.A} (𝒱 : View (Th := Th) T j 𝒜 z.ker) {g : 𝒱.σ.B →+* 𝒱.W} {v : T.primes}

theorem sep_stalk {w} (h : (z.comap 𝒜.ι).pt.Sep w) : (𝒜.P.map 𝒱.f).Sep w := fun _ _ ne =>
  of_not_not fun m => (h ne).ne_zero (sub_eq_zero.2 ((CollisionDescent.res_iff 𝒱).1 (CollisionDescent.res_eq.2 m)))

theorem cuts_stalk (h : 𝒜.Sends 𝒱.f (𝒱.σ.δ.map g)) {i k} (sp : ((z.comap 𝒜.ι).at 𝒱.le).Special {v.1} i k)
    (sep : ∀ w ∈ T.primes, Deep w → (z.comap 𝒜.ι).pt.Sep w) : Cuts v (𝒱.σ.δ.map g) (𝒱.f ∘ 𝒜.P.t) := by
  have pt := CollisionDescent.locPt 𝒜 𝒱.le
  have C (i) {a} (ha : a ∈ T.U) := pt.torus_cut 𝒱.σ.deep h.torus (fun j => h.le (InitialPoints₂.t_mem 𝒜 j)) h.order i ha fun w d => .inr (sep_stalk 𝒱 (sep w w.2 d))
  refine ⟨fun a ha => congrArg Units.val ((pt.torus_det 𝒱.σ.deep h.torus).2 a ha), fun i a ha => (C i ha).imp fun _ => And.left, fun i => ?_⟩
  obtain ⟨a, m, one, ne⟩ := sp.unit i
  obtain ⟨γ, e, r⟩ := C i m.1
  rw [Point.pt_at] at ne
  have u : IsUnit γ := (residue_ne_zero_iff_isUnit _).1 (r.trans_ne (mt (tripleAt_congr 𝒜.P (g := z.f)
    (by rw [← RingHom.comap_ker, ker_residue]; exact 𝒱.centre) i a).1 ne))
  exact ⟨⟨a, m⟩, one v (by simp), e.dvd.trans (u.mul_right_dvd.2 dvd_rfl)⟩

variable (cuts : Cuts v (𝒱.σ.δ.map g) (𝒱.f ∘ 𝒜.P.t))
include cuts

theorem low [IsLocalHom g] (hω : ∀ x, Ideal.Quotient.mk _ (g x) = 𝒱.ω (𝒱.σ.π x)) : Low 𝒱.σ := by
  rintro I ⟨_, a⟩ ⟨_, c⟩ m
  obtain ⟨i, sep⟩ := exists_sep (P := (· ∈ I)) a c
  have lt : i.castLE j.2.le < j := i.2
  obtain ⟨K, sq, hp, ht, ne⟩ := exists_tangent (t := 𝒱.f ∘ 𝒜.P.t) 𝒱.coord (ContinuationLifting.t_last 𝒱) (Fin.ne_last_of_lt lt)
  let ι := Fin.castLEEmb (show j + 1 ≤ n + 2 by omega)
  have mem {x} : 𝒱.σ.π x ∈ 𝒱.image K ↔ g x ∈ K := ContinuationLifting.mem_image 𝒱 (sup_le ((Ideal.span_singleton_le_iff_mem _).2 hp)
    (Ideal.span_le.2 (Set.image_subset_iff.2 fun l h => ht l (lt.trans_le h).ne'))) (hω x)
  have le : Ideal.span {(p : 𝒱.σ.Λ)} ⊔ maximalIdeal _ ^ 2 ≤ 𝒱.image K := by
    rw [pow_two] at sq ⊢
    refine sup_le (by rwa [Ideal.span_singleton_le_iff_mem, ← map_natCast 𝒱.σ.π, mem, map_natCast])
      (Ideal.mul_le.2 (𝒱.σ.onto.forall.2 fun x hx => 𝒱.σ.onto.forall.2 fun y hy => ?_))
    rw [← map_mul, mem, map_mul]
    exact sq (Ideal.mul_mem_mul (map_nonunit g x fun u => hx (u.map _)) (map_nonunit g y fun u => hy (u.map _)))
  refine ne (cuts.t_mem (I := I.map ι) (fun h => sep ((Finset.mem_map' ι (a := i.castSucc)).symm.trans (Iff.trans h (Finset.mem_map' ι (a := i.succ) (s := I))))) ht fun a ha => ?_)
  rw [Pt.coe_chr_map, ← g.map_one, ← map_sub, Finset.prod_map]; exact mem.1 (le (m a ha))

omit cuts in
theorem map_u {σ : Spot Th S j} (g : σ.B →+* R) (i a) : ((σ.δ.map g).chr (S.emb i a) : R) - 1 = g (σ.u i a) := by rw [Spot.u, map_sub, map_one]; rfl

theorem exists_t (P : Th.ComplexesTheorems) (hc : ∀ x, 𝒱.c (g x) = 𝒱.k (𝒱.e.φ x)) (ne : j ≠ .last n) : ∃ a : T.U₀, T.proj v a = 1 ∧ IsUnit (𝒱.e.ψ (𝒱.σ.eis.dL a)) ∧
    ∀ c ∈ T.U, g (𝒱.σ.u j.succ c) ∈ Ideal.span {g (𝒱.σ.u j.succ a)} ⊔ Ideal.span (𝒱.f ∘ 𝒜.P.t '' Set.Ioi j) := by
  obtain ⟨a, one, nm, dvd⟩ := cuts.exists_u (K := .span (𝒱.f ∘ 𝒜.P.t '' Set.Ioi j)) j (fun i h => Ideal.subset_span ⟨i, h, rfl⟩)
    ((faces (t := 𝒱.f ∘ 𝒜.P.t) 𝒱.coord (ContinuationLifting.t_last 𝒱) _).2.2 j ne (lt_irrefl j))
  simp only [map_u] at nm dvd
  refine ⟨a, one, of_not_not fun bad => nm (((CollisionDescent.hull 𝒱).back_t _).le ?_), dvd⟩
  obtain ⟨a₀, m, h⟩ := 𝒱.e.sheet.on.near.seed.exists_isT 𝒱.σ.large j.succ
  have u := (𝒱.e.isUnit_iff P ⟨a₀, m⟩).2 h
  obtain ⟨γ, l, d⟩ := exists_gamma P 𝒱.σ 𝒱.e u a.2.1
  have d' := map_dvd 𝒱.e.ψ (𝒱.σ.p_dvd_dL_sub_der_kummerClass P a)
  rw [map_natCast, map_sub] at d'
  have hγ : γ ∈ maximalIdeal _ := fun k => (maximalIdeal _).add_mem (Ideal.mem_of_dvd _ (d.sub d') ((𝒱.e.smooth P).2.1 0)) bad (by
    rw [sub_sub_sub_cancel_right, sub_add_cancel]; exact (k.map _).mul u)
  obtain ⟨x, y, hy, e⟩ := Ideal.mem_span_singleton_sup.1 (dvd a₀ m.1)
  have le : 𝒱.σ.subsequentParameterIdeal.map 𝒱.e.φ ≤ ((Ideal.span (𝒱.f ∘ 𝒜.P.t '' Set.Ioi j)).map 𝒱.c).comap 𝒱.k :=
    Ideal.map_le_iff_le_comap.2 <| (subsequentParameterIdeal_le_iff _).2 fun i lt a ha => by
      rw [Ideal.mem_comap, Ideal.mem_comap, ← hc, ← map_u g]
      exact Ideal.mem_map_of_mem _ (cuts.u_mem ha fun l h => Ideal.subset_span ⟨l, Fin.succ_lt_succ_iff.1 (lt.trans_le h), rfl⟩)
  rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ (isUnit_one_sub_self_of_mem_nonunits _ ((maximalIdeal _).mul_mem_left (𝒱.c x) (map_nonunit 𝒱.k γ hγ)))]
  convert add_mem (Ideal.mem_comap.1 (le l)) (Ideal.mul_mem_left _ (𝒱.k γ) (Ideal.mem_map_of_mem 𝒱.c hy)) using 1
  simp only [map_sub, map_mul, ← hc, ← e, map_add]; ring
end

variable {𝒜 : Base O (n + 1) b S} {α : Root F (n + 1)} {z : Point 𝒜.A}

theorem δ_eq {f : 𝒜.A →+* R} (h : ∀ x ∈ 𝒜.root α, f x = 0) {g} (hg : g ∈ Dec α.v) : (𝒜.P.map f).δ α.v α.j.castSucc g = (𝒜.P.map f).δ α.v α.j.succ g := by
  have := h _ (Ideal.mem_sup_left (Ideal.subset_span (.inl ⟨g, hg, rfl⟩)))
  simp only [map_sub, sub_eq_zero, Root.i, Root.k, GPt.δ_map] at this ⊢
  split_ifs at this; exacts [this, this.symm]

theorem kills (H : Imports F Th n) (𝒱 : View (Th := Th) T j 𝒜 z.ker) {v : T.primes} (wild : Wild v.1) {s} (sp : 𝒱.σ.IsReflectionTransition v j.castSucc s)
    (J : IsJet v fun f => residue _ (𝒱.σ.π (T.der (meas 𝒱.σ) f))) (rk : 𝒱.fam.corank ⟨residue _⟩ = 2) {g : 𝒱.σ.B →+* 𝒱.W} [IsLocalHom g]
    (hg : ∀ x, 𝒱.c (g x) = 𝒱.k (𝒱.e.φ x) ∧ Ideal.Quotient.mk _ (g x) = 𝒱.ω (𝒱.σ.π x)) (cuts : Cuts v (𝒱.σ.δ.map g) (𝒱.f ∘ 𝒜.P.t))
    {Ω : 𝒱.W →+* DualNumber R} {o : 𝒱.W →+* R} (ho : ∀ x, (Ω x).fst = o x) (co : IsCoord (Matrix.vecCons (p : R) (Fin.init (o ∘ 𝒱.f ∘ 𝒜.P.t))))
    (coll : 𝒱.σ.coll v j.castSucc ≤ RingHom.ker (o.comp g)) (inv : ∀ x, s x = x → (Ω (g x)).snd = 0) {a : T.U₀} (one : T.proj v a = 1)
    (ts : ∀ k > j, ∃ t, T.IsChartUnit 𝒱.σ.δ.centre k.succ t ∧ T.proj v t = 1 ∧ (k = .last n → t = a))
    (last : j = .last n → ∃ w : 𝒱.Wˣ, (𝒜.P.map (𝒱.c.comp 𝒱.f)).lastTriple T a = 𝒱.c w) {m : ℕ} {f}
    (adm : 𝒱.e.φ (𝒱.σ.u (.last _) a) ^ m * f ∈ 𝒱.e.Adm) : ∃ w, 𝒱.k f = 𝒱.c w ∧ (Ω w).snd = 0 := by
  have := co.1
  have := RegularLocalRings.isDomain R
  have := isSheet_noetherian H.one 𝒱.σ.large 𝒱.e.sheet
  have h0 : (o ∘ 𝒱.f ∘ 𝒜.P.t) (.last n) = 0 := by simp [ContinuationLifting.t_last 𝒱]
  obtain ⟨β⟩ := nonempty_bases 𝒱.σ.large.toFull 𝒱.fam.base wild
  obtain ⟨r, ⟨ι⟩⟩ := Finite.exists_equiv_fin (Set.Ioi j)
  choose t ht t1 top using fun i => ts _ (ι.symm i).2
  have pre {a₀ γ} (ratio : 𝒱.e.IsRatio a₀ γ) (one) := exists_pre β sp H 𝒱.fam 𝒱.e wild J rk (low 𝒱 cuts fun x => (hg x).2) ratio one ι.symm t ht t1
  have y0 (i) : (Ω (g (eqs 𝒱.σ s β i))).fst = 0 := (ho _).trans (coll (sub_mem_coll sp _))
  have cuts' : Cuts v (𝒱.σ.δ.map (o.comp g)) _ := cuts.map o
  have hp : ((side 𝒱.σ.eis (up v.1)).p : R) = p := congrArg _ 𝒱.σ.p_eq
  rcases j.le_last.eq_or_lt with rfl | lt
  · obtain ⟨w, hw⟩ := last rfl
    have unit := ContinuationLifting.isUnit_derivative_L 𝒱 H hw
    obtain ⟨γ, γ1, lead⟩ := 𝒱.e.exists_ratio H.one unit
    obtain ⟨⟨γ', triple, close⟩, G, _, _, W, -, Gu, rfl, fn, tan⟩ := pre ⟨unit, lead⟩ one
    have le := le_maximalIdeal (ContinuationLifting.prime_𝔱 𝒱).ne_top
    have pr := ContinuationLifting.prime_image 𝒱 le
    have reg := ContinuationLifting.reg_of_close 𝒱 H hw le (noDeep sp wild pr) γ1 triple fun k =>
      let ⟨s, r, a, b⟩ := close k; ⟨s, r, fun x m => a x (le_maximalIdeal pr.ne_top m), b⟩
    replace adm : G.t ^ m * f ∈ 𝒱.e.Adm := by rwa [W.t_eq, Gu]
    obtain ⟨𝔓, h, le, _, w, e, ew, K⟩ := W.last (Nat.eq_zero_of_not_pos fun h => (Fin.le_last _).not_gt (ι.symm ⟨0, h⟩).2) (ContinuationLifting.c_injective 𝒱) 𝒱.k g
      (fun x => (hg x).1) (fun x => ContinuationLifting.exists_eq 𝒱 fun y d => RegAt.mono (reg x) (le_maximalIdeal d.prime.ne_top)) Ω y0
      (by rw [ho, Gu]; exact (map_u (o.comp g) ..).symm.trans (cuts'.u_mem (K := ⊥) a.2.1 fun i h => Fin.last_le_iff.1 (Fin.succ_le_succ_iff.1 h) ▸ h0))
      inv (hp.trans_ne fun e => (faces co h0 ∅).2.1 (e ▸ zero_mem _)) (fn _ adm)
    exact ⟨w, ew, K (tan 𝔓 h (off co h0 H.one 𝒱.e cuts' h.prime (le_sup_left.trans h.le) (fun x m => (ho _).symm.trans (le x m)) a.2.1
      (by have := h.t_notMem; rwa [Gu] at this)) _ (e ▸ adm))⟩
  · obtain ⟨a₀, one, unit, dvd⟩ := exists_t 𝒱 cuts H.one (fun x => (hg x).1) lt.ne
    obtain ⟨γ, -, lead⟩ := 𝒱.e.exists_ratio H.one unit
    obtain ⟨-, G, _, _, W, Gw, Gu, -, fn, tan⟩ := pre ⟨unit, lead⟩ one
    obtain ⟨_, -, nm⟩ := faces co h0 (Set.Ioi j)
    obtain ⟨_, char, -⟩ := faces co h0 (Set.Ici j)
    have ev (i) (a) : ((Ω.comp g) (𝒱.σ.u i a)).fst = _ := (ho _).trans (map_u (o.comp g) i a).symm
    replace dvd (c : T.U₀) : ((Ω.comp g) (G.u c)).fst ∈ Ideal.span {((Ω.comp g) (G.u a₀)).fst} ⊔ Ideal.span (o ∘ 𝒱.f ∘ 𝒜.P.t '' Set.Ioi j) := by
      simpa only [Ideal.map_sup, Ideal.map_span, Set.image_singleton, ← Set.image_comp, RingHom.comp_apply, ho, Gu] using Ideal.mem_map_of_mem o (dvd c c.2.1)
    obtain ⟨𝔓, h, le, K⟩ := W.early (Ω.comp g) (fun x (m : _ = _) => by simp [show g x = 0 from ContinuationLifting.c_injective 𝒱 (by simp [(hg x).1, m])]) y0 inv
      (.span (o ∘ 𝒱.f ∘ 𝒜.P.t '' Set.Ioi j)) (.span (o ∘ 𝒱.f ∘ 𝒜.P.t '' Set.Ici j)) (Ideal.span_mono (Set.image_mono Set.Ioi_subset_Ici_self))
      (fun i => by rw [Gw, ev]; exact cuts'.u_mem (ht i).1 fun l h => Ideal.subset_span ⟨l, lt_of_lt_of_le (ι.symm i).2 (Fin.succ_le_succ_iff.1 h), rfl⟩)
      (fun m => by
        obtain ⟨c, -, k, -⟩ := cuts'.exists_u j (fun i h => Ideal.subset_span (Set.mem_image_of_mem _ h)) (nm j lt.ne (lt_irrefl j))
        rw [← ev, ← Gu] at k
        exact k (sup_le ((Ideal.span_singleton_le_iff_mem _).2 m) le_rfl (dvd c)))
      (by rw [Gu, ev]; exact cuts'.u_mem a₀.2.1 fun l h => Ideal.subset_span ⟨l, Fin.succ_le_succ_iff.1 h, rfl⟩) (by rwa [hp]) dvd
    have e : G.w (ι ⟨_, lt⟩) = 𝒱.σ.u (.last _) a := by rw [Gw, top _ (by simp)]; simp
    rw [← e] at adm
    obtain ⟨f, -, rfl⟩ := ((fn _ adm).of_pow_mul _ m).exists_eq rfl W.ample (m := 0) (by simp)
    exact ⟨g f, (hg f).1.symm, K (ι ⟨_, lt⟩) m f (tan 𝔓 h (off co h0 H.one 𝒱.e cuts' h.prime (le_sup_left.trans h.le)
      (fun x m => (ho _).symm.trans (le x m)) a.2.1 (e ▸ h.w_notMem _)) _ (by rwa [map_mul, map_pow]))⟩

end ArtinAllFields.EisensteinContinuation₃.WildCollision
