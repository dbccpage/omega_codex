import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.LowerEigenline
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.GermDeformation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Neighbourhood
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.PrimitiveIdempotents
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
open CategoryTheory IsLocalRing Gal Function ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W R B H : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S T : D.K.Lev} [CommRing R] [CommRing B] [CommRing H]
open Ex
seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blkWild Sh.Num.ordWild Frame.cxR

theorem exists_desc {f : B →+* H} (su : Surjective f) (g : B →+* R) (l : RingHom.ker f ≤ RingHom.ker g) : ∃ h : H →+* R, h.comp f = g :=
  ⟨f.liftOfSurjective su ⟨g, l⟩, RingHom.liftOfRightInverse_comp ..⟩

theorem le_ker {I : Ideal B} {g : B →+* H} (l : I ≤ RingHom.ker g) (f : H →+* R) : I ≤ RingHom.ker (f.comp g) := fun _ m => (congrArg f (l m)).trans f.map_zero

theorem ker_res [IsLocalRing R] (g : B →+* R) : RingHom.ker ((residue R).comp g) = (maximalIdeal R).comap g := by rw [← RingHom.comap_ker, ker_residue]

theorem exists_quots {T : Type} [CommRing T] [IsCNL B] {ι : R →+* T} {N J 𝔮 ρ g w} {π : B →+* H} (nb : IsNbhd ι N 𝔮 ρ π g) (lN : N ≤ J) (pr : J.IsPrime) (reg : RegAt J 𝔮) {I}
    (sup : I ⊔ .span {ρ w} = germ π g J) (can : ∀ x, ρ w * x ∈ I → x ∈ I) :
    ∃ (C C' : Type) (_ : CommRing C) (_ : CommRing C') (_ : IsCNL C) (_ : IsDomain C) (q : B →+* C) (h : H →+* C') (k : C →+* C'), Surjective q ∧ RingHom.ker q = I ∧ Surjective k ∧
      RingHom.ker k = .span {q (ρ w)} ∧ (∀ x, k (q x) = h (π x)) ∧ RingHom.ker (h.comp g) = J ∧ ∀ γ : T →+* C, γ.comp ι = q.comp ρ → k.comp γ = h.comp g → IsChart (ι w) J 𝔮 γ := by
  have r := nb.regular lN reg
  obtain ⟨r', nw⟩ := regular_of_sup (sup ▸ r) can
  have gp := (Ideal.Quotient.isDomain_iff_prime (germ π g J)).1 (RegularLocalRings.isDomain _)
  obtain ⟨C, _, _, _, q, sq, rfl⟩ : ∃ (C : Type) (_ : CommRing C) (_ : IsCNL C) (_ : IsDomain C) (q : B →+* C), Surjective q ∧ RingHom.ker q = I :=
    ⟨B ⧸ I, _, isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective, (RegularLocalRings.isDomain _), _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  obtain ⟨C', _, h, sh, kh⟩ : ∃ (C : Type) (_ : CommRing C) (h : H →+* C), Surjective h ∧ RingHom.ker h = J.map g := ⟨_, _, _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  rw [germ, ← kh, RingHom.comap_ker] at sup gp
  obtain ⟨k, e⟩ := exists_desc sq _ (le_sup_left.trans sup.le)
  have sp : (RingHom.ker (h.comp π)).map q = .span {q (ρ w)} := by rw [← sup, Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker q).2 le_rfl, Ideal.map_span]; simp
  have kk : RingHom.ker k = .span {q (ρ w)} := by rw [← sp, ← e, ← RingHom.comap_ker, Ideal.map_comap_of_surjective _ sq]
  have kg : RingHom.ker (h.comp g) = J := by rw [← RingHom.comap_ker, kh, nb.comap_map lN]; exact (sat_le pr le_rfl reg.le).antisymm (le_sat nb.prime)
  have sk : Surjective k := .of_comp (g := q) (show Surjective (k.comp q) from e ▸ sh.comp nb.surj)
  refine ⟨C, C', _, _, ‹_›, ‹_›, q, h, k, sq, rfl, sk, kk, RingHom.congr_fun e, kg, fun γ a b => ?_⟩
  replace b (x) : k (γ x) = h (g x) := RingHom.congr_fun b x
  have hw : γ (ι w) = q (ρ w) := RingHom.congr_fun a w
  have : Nontrivial C' := ⟨_, _, fun e => pr.one_notMem (kg.le e)⟩
  have := h.domain_nontrivial
  have := IsLocalRing.of_surjective' π nb.surj
  have := IsLocalHom.of_surjective h sh
  have := IsLocalHom.of_surjective k sk
  have un {x y} (e : k x = h y) : IsUnit x ↔ IsUnit y := by rw [← isUnit_map_iff k, e, isUnit_map_iff]
  have unit {r} := (un (b r)).trans (nb.unit r)
  refine ⟨nb.prime, unit, le_antisymm (Ideal.map_le_iff_le_comap.2 fun r m u => unit.1 u m) ?_, fun x => ?_, ?_, ?_, fun {K r} l m => ?_⟩
  · rw [← map_maximalIdeal_of_surjective q sq, ← nb.max, Ideal.map_map, ← a, ← Ideal.map_map]; exact Ideal.map_mono Ideal.map_comap_le
  · obtain ⟨y, e⟩ := sh (k x)
    obtain ⟨c, d, nd, m⟩ := nb.res y
    exact ⟨c, d, nd, mt (un (by simp [b, e])).1 m⟩
  · rw [hw, ← Ideal.span_singleton_prime fun z => nw (Ideal.mem_sup_left z), ← sp]; exact Ideal.map_isPrime_of_surjective sq (le_sup_left.trans sup.le)
  · intro r; rw [← Ideal.mem_span_singleton, hw, ← kk, ← kg, RingHom.mem_ker, b]; rfl
  · replace m := Ideal.mem_map_of_mem k m
    rw [Ideal.map_map, show k.comp γ = h.comp g from RingHom.ext b, b, ← Ideal.map_map, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' h sh, kh, sup_eq_left.2 (Ideal.map_mono l)] at m
    exact (nb.comap_map (lN.trans l)).le m

variable {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} (τ : 𝔣.Tower 𝔫) (Z : Set (𝔣.Ops 𝔫)) (𝔠 : Cond D.K) (J₀ J 𝔮 : Ideal (𝕋 (OO W) D.K n))

structure Chart [IsLocalRing B] (γ : 𝕋 (OO W) D.K n →+* B) (e : 𝔣.Ops 𝔫 →₀ B) (val : 𝔣.Ops 𝔫 → B) : Prop extends IsChart (uT _ _ n).w J 𝔮 γ where
  ker : rel₀ _ n S ⊔ relWt _ n 𝔠 ≤ RingHom.ker γ
  fin : ((Ideal.Quotient.mk (RingHom.ker γ)).comp 𝔣.ι).Finite
  supp : ∀ T ∈ e.support, T ∈ 𝔣.monos Z
  on_ : 𝔣.CutsOutRankOneEigenmodule τ γ e val
  ord : ∀ {R : Type} [CommRing R] (f : B →+* R), f (γ (uT _ _ n).w) = 0 → Val Z J₀ (f.comp γ) (f ∘ val)
  univ : ∀ {R : Type} [CommRing R] [IsCNL R] (g : _ →+* R), (maximalIdeal R).comap g = 𝔮 → rel₀ _ n S ⊔ relWt _ n 𝔠 ≤ RingHom.ker g → Univ τ Z J₀ g (∃ f : B →+* R, f.comp γ = g) ∧
    ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (ρ : _) (f : B →+* R) (e : _) (I : _) (θ val : _ → B), f.comp ρ = g.comp 𝔣.ι ∧ Unital (𝔣.monos Z : Set (𝔣.Ops 𝔫)) θ e ∧
      (𝔣.cxR τ ρ).Resolves e (Sh.top (n + 1) 𝔫.K) I val ∧ (∀ T ∈ 𝔣.monos Z, 𝔣.ThVal J₀ ((residue R).comp g) T (residue R (f (θ T)))) ∧
      ∀ T ∈ 𝔣.polys Z, 𝔣.ThVal J₀ ((residue R).comp g) T (residue R (f (val T)))

variable {τ Z 𝔠 J₀ J 𝔮} [IsCNL B] {ρ : OO 𝔣.Λ →+* B} {e : 𝔣.Ops 𝔫 →₀ B} {val : 𝔣.Ops 𝔫 → B} {I : Ideal B} {B' : Type} [CommRing B'] [IsLocalRing B'] {f : B →+* B'} (su : Surjective f)
  (res : (𝔣.cxR τ (f.comp ρ)).Resolves (emap f e) (Sh.top (n + 1) 𝔫.K) (I.map f) (f ∘ val))
include su res

theorem res_map (q : B →+* R) (l : RingHom.ker f ≤ RingHom.ker q) : Top (Sh.top (n + 1) 𝔫.K) (𝔣.cxR τ (q.comp ρ)) (emap q e) (q '' I) (q ∘ val) ∧
    (I ≤ RingHom.ker q → ∃ c : Vec (𝔣.cxR τ (q.comp ρ)).X (Sh.top (n + 1) 𝔫.K), c.IsProj (OrdinaryComplexParts.act _ (emap q e)) ∧ ∀ T, c.val (OrdinaryComplexParts.op _ T) = q (val T)) := by
  obtain ⟨q, rfl⟩ := exists_desc su q l
  rw [RingHom.comp_assoc, ← extendedMap_comp]
  have t := (top_of res q).eqv (𝔣.cxR_baseChange ..)
  exact ⟨⟨t.1, t.2, fun r ⟨x, m, e⟩ => t.3 r ⟨_, Ideal.mem_map_of_mem f m, e⟩, t.4⟩, fun l => res.vec (f := q) (Ideal.map_le_iff_le_comap.2 l) (𝔣.cxR_baseChange ..)⟩

theorem univ_of [IsLocalRing R] (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) {θ} (un : Unital (𝔣.monos Z : Set (𝔣.Ops 𝔫)) θ e) {g : 𝕋 (OO W) D.K n →+* R} (F : B →+* R) (l : RingHom.ker f ≤ RingHom.ker F)
    (eq : F.comp ρ = g.comp 𝔣.ι) (le : J₀ ≤ RingHom.ker ((residue R).comp g)) (ag : ∀ T ∈ 𝔣.monos Z, 𝔣.ThVal J₀ ((residue R).comp g) T (residue R (F (θ T)))) {P : Prop}
    (h : I ≤ RingHom.ker F → (∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, F (val (𝔫.hecke _ S _ v.1 i)) = g ((uT _ _ n).rev v i)) → P) : Univ τ Z J₀ g P := by
  have t := (res_map su res F l).1
  rw [eq] at t
  replace un := un.map F
  generalize emap F e = E at *
  refine ⟨E, un.1, fun θ' k => ne_of_eq_of_ne ?_ (un.2.map (residue R)).ne_zero, t.above _ (lt_add_one _), fun x l u k => h (fun r m => u.mul_left_eq_zero.1 ?_) fun v m i => u.mul_right_cancel ?_⟩
  · rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun T m => by rw [(k T (Frame.monos_le (un.1 T m))).unique le (ag T (un.1 T m))]; rfl
  · rw [← smul_eq_mul, ← l.map_smul, t.kill _ ⟨r, m, rfl⟩, l.map_zero]
  · have := t.val (𝔫.hecke _ S _ v.1 i) x
    rw [homologyMap_op_eq_rep, ← act_comm hZ fun T m => Frame.monos_le (un.1 T m), t.idem] at this
    rw [← k v m, homologyMap_op_eq_rep, this, l.map_smul, smul_eq_mul, Function.comp_apply]

theorem chart_of {N g θ} {π : B →+* H} (nb : IsNbhd 𝔣.ι N 𝔮 ρ π g) (li : NeighbourhoodExistence.Lifts ρ) (th₀ : 𝔣.HasTheta Z J₀) (th : 𝔣.HasTheta Z J) (lN : N ≤ J₀) (l₀ : J₀ ≤ J) (reg : RegAt J 𝔮)
    (fin : ∃ c, 𝔫.IsFin 𝔣.y.st (p ^ c) τ) (up : IsUnit (p : B)) (un : Unital (𝔣.monos Z : Set (𝔣.Ops 𝔫)) θ e)
    (ag : ∀ (K : Type) [Field K] (h : H →+* K), RingHom.ker (h.comp π) = maximalIdeal B → ∀ T ∈ 𝔣.monos Z, 𝔣.ThVal J₀ (h.comp g) T (h (π (θ T))))
    (kf : RingHom.ker f = (𝔣.weightIdeal₂ 𝔠).map ρ) (lI : RingHom.ker f ≤ I) (sup : I ⊔ .span {ρ 𝔣.wInLimitRing} = germ π g J) (can : ∀ x, ρ 𝔣.wInLimitRing * x ∈ I → x ∈ I)
    (ord : ∀ (R : Type) [CommRing R] (h : H →+* R), J ≤ RingHom.ker (h.comp g) → (∀ T ∈ 𝔣.polys Z, 𝔣.ThVal J₀ (h.comp g) T (h (π (val T)))) ∧
      ∃ c : Vec (𝔣.cxR (𝔣.ord 𝔫) ((h.comp π).comp ρ)).X (Sh.top (n + 1) 𝔫.K), ∀ T, c.val (OrdinaryComplexParts.op _ T) = h (π (val T))) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsCNL C) (_ : IsDomain C) (γ : _ →+* C) (e : _) (val : _), Chart τ Z 𝔠 J₀ J 𝔮 γ e val := by
  obtain ⟨C, C', _, _, _, _, q, h, k, sq, kq, sk, kk, sqr, kg, ch⟩ := exists_quots nb (lN.trans l₀) th.line.prime reg sup can
  obtain ⟨tv, vec⟩ := ord C' h kg.ge
  rw [show (h.comp π).comp ρ = (h.comp g).comp 𝔣.ι from RingHom.ext fun a => congrArg h (nb.comm a).symm] at vec
  simp only [← sqr] at tv vec
  obtain ⟨γ, a, b, rl, on_, fi⟩ := exists_point th.deep th.letter th.line.prime th.finite ((le_sup_left.trans le_sup_left).trans th.rels_le) fin
    (map_natCast q p ▸ up.map q) (π := k) (ρ := q.comp ρ) kg (RingHom.ext fun a => (congrArg h (nb.comm a)).trans (sqr _).symm) (fun T m => Frame.monos_le ((un.map q).1 T m))
    ((res_map su res q (lI.trans kq.ge)).2 kq.ge) fun v m i => (tv _ (Subring.subset_closure (.inr (.inl ⟨_, _, rfl⟩)))).unique (l₀.trans kg.ge) (th₀.hecke m i)
  replace ch := ι_w 𝔣 ▸ ch γ a b
  rw [← b] at tv vec kg
  refine ⟨C, _, ‹_›, ‹_›, γ, _, _, ch, rel_sup_relWt_le (𝔣 := 𝔣) rl ?_, fi, (un.map q).1, on_, fun F z => ?_, fun {R} _ _ G ce ker => ?_⟩
  · rw [RingHom.comap_ker, a, ← RingHom.comap_ker, kq, ← Ideal.map_le_iff_le_comap, ← kf]; exact lI
  · obtain ⟨F, rfl⟩ := exists_desc sk F (by rwa [kk, Ideal.span_singleton_le_iff_mem, ← q.comp_apply, ← a, γ.comp_apply, ι_w])
    have : 𝔣.Has (𝔣.ord 𝔫) (k.comp γ) fun T => k (q (val T)) := has_iff.2 ⟨fun v m i T => (on_.1 v m i T).imp (fun e => (congrArg k e).trans (k.map_mul ..)) fun e => (congrArg k e).trans (k.map_mul ..), vec⟩
    rw [RingHom.comp_assoc]
    exact ⟨th₀, le_ker (l₀.trans kg.ge) F, this.map F, fun T m => (tv T m).map F⟩
  have kr := (ker_res G).trans ce
  obtain ⟨s, sg, ks⟩ := nb.exists_centre kr
  obtain ⟨F, Fρ, Fs⟩ := li R (G.comp 𝔣.ι) (s.comp π) ⟨fun x u => by_contra fun n => u.ne_zero (ks.ge n)⟩ (RingHom.ext fun a => (congrArg s (nb.comm a).symm).trans (RingHom.congr_fun sg _))
  have lf : RingHom.ker f ≤ RingHom.ker F := by rw [kf, Ideal.map_le_iff_le_comap, RingHom.comap_ker, Fρ]; exact fun _ m => ker m
  replace ag := ag _ s ks
  replace ord := (ord _ s (by rw [sg, kr]; exact reg.le)).1
  simp only [sg, show ∀ x, s (π x) = residue R (F x) from RingHom.congr_fun Fs.symm] at ag ord
  refine And.symm ⟨?_, univ_of su res th.letter un F lf Fρ ((l₀.trans reg.le).trans kr.ge) ag fun l eig => ?_⟩
  · obtain ⟨F, rfl⟩ := exists_desc su F lf
    exact ⟨B', _, ‹_›, f.comp ρ, F, _, _, _, _, Fρ, un.map f, res, ag, ord⟩
  obtain ⟨F, rfl⟩ := exists_desc sq F (kq.trans_le l)
  refine ⟨F, point_ext 𝔣 th.finite ?_ (by rw [RingHom.comp_assoc, a]; exact Fρ) fun v m i => (congrArg F (hecke_val on_.has v m i).symm).trans (eig v m i)⟩
  refine List.forall_mem_cons.2 ⟨⟨le_ker rl F, fun r m => ?_⟩, List.forall_mem_singleton.2 ⟨le_sup_left.trans ker, reg.le.trans ce.ge⟩⟩
  obtain ⟨x, e⟩ := sq (γ r)
  rw [Ideal.mem_comap, F.comp_apply, ← e, ← residue_eq_zero_iff]
  exact (RingHom.congr_fun Fs x).trans (ks.ge fun u => ch.unit.1 (e ▸ u.map q) (reg.le m))

end ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
