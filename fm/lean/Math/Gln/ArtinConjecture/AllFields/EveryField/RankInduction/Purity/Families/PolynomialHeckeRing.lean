import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaCoefficients.FiniteSubalgebra
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Twists.Frame
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
open CategoryTheory IsLocalRing Gal Function ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W R B H : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S T : D.K.Lev} [CommRing R] [CommRing B] [CommRing H]
open scoped Fr
open HeckeTwists (kap)

theorem nakayama [IsNoetherianRing R] [IsNoetherianRing B] [IsLocalRing B] (a : R →+* B) (f : B →+* H) (fin : (f.comp a).Finite) (E : Subring B) (le : ∀ r, a r ∈ E)
    {s : Set B} (hs : ∀ x ∈ s, x ∈ E ∧ x ∈ maximalIdeal B) (gen : ∀ r, ∃ c ∈ E, r - c ∈ Ideal.span s) (m : ℕ) (r) : ∃ c ∈ E, r - c ∈ RingHom.ker f ^ m := by
  rcases eq_or_ne m 0 with rfl | ne; exact ⟨0, zero_mem _, by simp⟩
  let := a.toAlgebra; let := (f.comp a).toAlgebra
  have : Module.Finite R H := fin
  have : Module.Finite R (B ⧸ RingHom.ker f) := .of_injective (Ideal.kerLiftAlg (⟨f, fun _ => rfl⟩ : B →ₐ[R] H)).toLinearMap f.kerLift_injective
  have : Module.Finite R (B ⧸ RingHom.ker f ^ m) := Module.finite_of_surjective_of_ker_le_nilradical (Ideal.Quotient.factorₐ R (Ideal.pow_le_self ne))
    (Ideal.Quotient.factor_surjective (Ideal.pow_le_self ne))
    (by rintro ⟨x⟩ e; exact ⟨m, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.1 e) m)⟩) (IsNoetherian.noetherian _)
  have : Module.Finite E (B ⧸ RingHom.ker f ^ m) := RingHom.finite_algebraMap.1 (.of_comp_finite (f := a.codRestrict E le) (RingHom.finite_algebraMap.2 this))
  obtain ⟨M, _, _, fg, π, su, k⟩ : ∃ (M : Type) (_ : AddCommGroup M) (_ : Module E M) (_ : Module.Finite E M) (π : B →ₗ[E] M), Surjective π ∧ ∀ r, π r = 0 ↔ ∃ c : E, r - c ∈ RingHom.ker f ^ m :=
    ⟨_ ⧸ (Algebra.linearMap E (B ⧸ RingHom.ker f ^ m)).range, _, _, .quotient _ _, Submodule.mkQ _ ∘ₗ (Ideal.Quotient.mkₐ E _).toLinearMap,
      (Submodule.mkQ_surjective _).comp Ideal.Quotient.mk_surjective, fun r => (Submodule.Quotient.mk_eq_zero _).trans (exists_congr fun c => eq_comm.trans Ideal.Quotient.eq)⟩
  obtain ⟨u, mu, z⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul ((maximalIdeal B).comap E.subtype) _ fg.1 fun x _ => by
    obtain ⟨r, rfl⟩ := su x
    obtain ⟨c, mc, h⟩ := gen r
    obtain ⟨n, y, x, e⟩ := Submodule.mem_span_set'.1 h
    rw [← sub_zero (π r), ← (k c).2 ⟨⟨c, mc⟩, by simp⟩, ← map_sub, ← e, map_sum]
    refine sum_mem fun i _ => ?_
    rw [show y i • (x i).1 = (⟨_, (hs _ (x i).2).1⟩ : E) • y i from mul_comm (y i) _, map_smul]
    exact Submodule.smul_mem_smul (hs _ (x i).2).2 trivial
  obtain ⟨y, rfl⟩ : u.1 ∣ r := (isUnit_of_mem_nonunits_one_sub_self _ (sub_mem_comm_iff.1 (show u.1 - 1 ∈ maximalIdeal B from mu))).dvd
  exact ((k _).1 ((π.map_smul u y).trans (z _ trivial))).elim fun c h => ⟨c, c.2, h⟩

section
open Polynomial
def rv (a : Fin (n + 1) → R) (i : ℕ) : R := (((X ^ (n + 1) + poly a).comp (X - 1)).reflect (n + 1)).coeff i

theorem map_reversedCoeff (f : R →+* B) (a : Fin (n + 1) → R) (i) : f (rv a i) = rv (f ∘ a) i := by
  simp only [rv, coeff_reflect, ← coeff_map]; simp [Polynomial.map_comp, HeckeTwists.poly_map]

theorem reversedCoeff_injective {a b : Fin (n + 1) → R} (h : ∀ i, rv a i = rv b i) (i) : a i = b i := by
  have := congrArg (fun P => ((reflect (n + 1) P).comp (X + 1)).coeff i) (Polynomial.ext h)
  simp only [reflect_reflect, Polynomial.comp_assoc] at this
  simpa [HeckeTwists.poly_lt] using this

theorem exists_reversedCoeff_eq [IsDomain R] (c : ℕ → R) (z : c 0 = 1) (big : ∀ i, n + 1 < i → c i = 0) : ∃ a : Fin (n + 1) → R, rv a = c := by
  obtain ⟨P, m, d, e⟩ : ∃ P : R[X], P.Monic ∧ P.natDegree = n + 1 ∧ ∀ i, (P.reflect (n + 1)).coeff i = c i := by
    have lt : (poly fun k : Fin (n + 1) => c (n + 1 - k)).degree < (n + 1 : ℕ) := degree_sum_fin_lt _
    refine ⟨_, monic_X_pow_add lt, by rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow], fun i => ?_⟩
    rw [coeff_reflect]
    obtain l | l := lt_or_ge (n + 1) i
    · simp [revAt_eq_self_of_lt l, big i l, l.ne', HeckeTwists.poly_gt _ (Nat.lt_of_succ_lt l)]
    obtain rfl | ne := eq_or_ne i 0
    · simp [z, HeckeTwists.poly_gt _ n.lt_add_one]
    rw [revAt_le l, coeff_add, coeff_X_pow, if_neg (by omega), zero_add, HeckeTwists.poly_lt _ ⟨n + 1 - i, by omega⟩, Nat.sub_sub_self l]
  have k := (m.comp_X_add_C 1).as_sum
  rw [natDegree_comp, natDegree_X_add_C, mul_one, d, Finset.sum_range] at k
  exact ⟨fun i => (P.comp (X + C 1)).coeff i, _root_.funext fun i => by rw [rv, poly, ← k, Polynomial.comp_assoc, ← e]; simp⟩
end

variable (S) in
def IsNonHeckeCoordinate (c : TCo D.K n) : Prop := ∀ v i, c = .a v i → v.1 ∈ S.primes

theorem η_mem {v : TamePrime D.K} (m : v.1 ∉ S.primes) (i) : (uT (OO W) D.K n).η v i ∈ rel₀ (OO W) n S := HeckeTwists.mem_rel₀ fun _ _ _ _ g _ l => ((rel₀_le_ker g).1 l).2 v m i

theorem rel₀_congr [IsCNL B] [Algebra (OO W) B] (f g : 𝕋 (OO W) D.K n →ₐ[OO W] B) (_ : IsLocalHom f) (_ : IsLocalHom g) (e : ∀ c, IsNonHeckeCoordinate S c → g (Ser.X _ c) = f (Ser.X _ c))
    (l : rel₀ _ n S ≤ RingHom.ker f) : rel₀ _ n S ≤ RingHom.ker g := by
  rw [rel₀_le_ker] at l ⊢
  simpa only [uT, Dat.of, Par.of, map_add, map_one, fun a => e (.par a) nofun, fun v i => e (.η v i) nofun] using l

variable (𝔣 : Frame W n S)

theorem exists_sub_mem_of_isNonHeckeCoordinate {c} (h : IsNonHeckeCoordinate S c) : ∃ a, kap 𝔣 a - Ser.X _ c ∈ rel₀ (OO W) n S := by
  have k {r} (h : r ∈ (kap 𝔣).range) : ∃ a, kap 𝔣 a - r ∈ rel₀ (OO W) n S := h.imp fun _ e => by simp [e]
  rcases c with (_ | ⟨v, g, i⟩) | ⟨v, i⟩ | ⟨v, i⟩
  · exact k ⟨.X 𝔣.w, by rw [HeckeTwists.kap_X, 𝔣.var_w]⟩
  · exact ⟨(𝔣.y.δ i (S.loc v.1.place g.1)).1 - 1, by rw [map_sub, map_one, sub_sub]; exact 𝔣.δ v g i⟩
  · by_cases m : v.1 ∈ S.primes
    exacts [k ⟨_, HeckeTwists.kap_η 𝔣 ⟨⟨v, m⟩, v.2⟩ i⟩, ⟨0, sub_mem (by simp) (η_mem m i)⟩]
  · exact k (ThetaCoefficients.a_mem (kap 𝔣).range (P := uT _ _ n) (v := v) (fun j => ⟨(-1) ^ (j.1 + 1) * 𝔣.y.s ⟨⟨v, h v i rfl⟩, v.2⟩ j, by simp [HeckeTwists.kap_s, ← mul_assoc, ← mul_pow]⟩) i)

theorem generates {J} (fin : ((Ideal.Quotient.mk J).comp 𝔣.ι).Finite) (m : ℕ) (r) (E : Subring _) (hι : ∀ a, 𝔣.ι a ∈ E)
    (hv : ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, (uT _ D.K n).rev v i ∈ E) : ∃ s ∈ E, r - s ∈ rel₀ _ n S ⊔ J ^ m := by
  obtain ⟨e, he⟩ := 𝔣.exists_equiv
  obtain ⟨s, hr, hs⟩ := ((SerAux.inc_res r).and (Filter.eventually_all.2 fun k => SerAux.ev_mem (𝔣.var k))).exists
  have fix (a) : SerAux.inc _ s (SerAux.res _ s (𝔣.ι a)) = 𝔣.ι a := by
    rw [he]
    exact AlgHom.congr_fun (Ser.hom_ext (((SerAux.inc _ s).comp (SerAux.res _ s)).comp _) _ fun k => by simp [Ser.ev_X fun k => Ser.X_mem (𝔣.var k), SerAux.res_X (hs k)]) _
  obtain ⟨E', k⟩ : ∃ E' : Subring (𝕋 (OO W) D.K n), ∀ {r}, r ∈ E' ↔ ∃ c ∈ E, c - r ∈ rel₀ _ n S :=
    ⟨(E.map (Ideal.Quotient.mk (rel₀ _ n S))).comap (Ideal.Quotient.mk _), by simp [Ideal.Quotient.eq]⟩
  have le {r} (m : r ∈ E) : r ∈ E' := k.2 ⟨r, m, by simp⟩
  have X (c) : Ser.X _ c ∈ E' := by
    by_cases o : IsNonHeckeCoordinate S c; exact (exists_sub_mem_of_isNonHeckeCoordinate 𝔣 o).elim fun _ h => k.2 ⟨_, hι _, h⟩
    unfold IsNonHeckeCoordinate at o; push Not at o
    obtain ⟨v, i, rfl, o⟩ := o
    exact le (ThetaCoefficients.a_mem E (fun _ => hv v o _) i)
  obtain ⟨c, mc, h⟩ := nakayama ((SerAux.res _ s).toRingHom.comp 𝔣.ι) ((Ideal.Quotient.mk J).comp (SerAux.inc _ s).toRingHom) (by convert fin using 1; ext; simp [fix])
    (E'.comap (SerAux.inc _ s).toRingHom) (fun a => by simpa [fix] using le (hι a)) (s := Set.range .X) (Set.forall_mem_range.2 fun i => ⟨by simpa using X _, Fr.X_mem i⟩)
    (fun r => ⟨algebraMap _ _ r.constantCoeff, by simpa [he] using le (hι (e.symm (algebraMap _ _ r.constantCoeff))), ArtinSoluble.Iwasawa.Adic.sub_C_mem r⟩) m (SerAux.res _ s r)
  obtain ⟨d, md, z⟩ := k.1 mc
  rw [← RingHom.comap_ker, Ideal.mk_ker] at h
  exact ⟨d, md, sub_mem_comm_iff.1 (by simpa [hr] using Submodule.sub_mem_sup z (Ideal.mem_comap.1 (Ideal.le_comap_pow _ m h)))⟩

theorem point_ext {J} (fin : ((Ideal.Quotient.mk J).comp 𝔣.ι).Finite) [IsNoetherianRing B] [IsLocalRing B] {g g' : _ →+* B}
    (h : ∀ f ∈ [g, g'], rel₀ _ n S ≤ RingHom.ker f ∧ J ≤ (maximalIdeal B).comap f) (e : g.comp 𝔣.ι = g'.comp 𝔣.ι)
    (e' : ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, g ((uT _ D.K n).rev v i) = g' ((uT _ D.K n).rev v i)) : g = g' := by
  refine RingHom.ext fun r => sub_eq_zero.1 ((Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal B).ne_top).le (Ideal.mem_iInf.2 fun m => ?_))
  obtain ⟨s, e : g s = g' s, k⟩ := generates 𝔣 fin m r (g.eqLocus g') (RingHom.congr_fun e) e'
  have this (f o) : (f : _ →+* B) (r - s) ∈ maximalIdeal B ^ m :=
    sup_le ((h f o).1.trans (Ideal.comap_mono bot_le)) ((Ideal.pow_right_mono (h f o).2 m).trans (Ideal.le_comap_pow f m)) k
  simpa [e] using sub_mem (this g (by simp)) (this g' (by simp))

theorem exists_retract : ∃ r : 𝕋 (OO W) D.K n →+* OO 𝔣.Λ, rel₀ _ n S ≤ RingHom.ker r ∧ (∀ a, r (𝔣.ι a) = a) ∧ (∀ a : OO W, 𝔣.ι (r (algebraMap _ _ a)) = algebraMap _ _ a) ∧
    ∀ c, 𝔣.ι (r (Ser.X _ c)) - (if IsNonHeckeCoordinate S c then Ser.X _ c else 0) ∈ rel₀ _ n S := by
  obtain ⟨e, he⟩ := 𝔣.exists_equiv
  have jX := Ser.ev_X (O := OO W) fun k => Ser.X_mem (O := OO W) (𝔣.var k)
  generalize Ser.ev (OO W) (fun k => Ser.X (OO W) (𝔣.var k)) = j at he jX
  have le : rel₀ (OO W) n S ≤ maximalIdeal _ := le_maximalIdeal fun t => one_ne_zero (α := OO 𝔣.Λ) (𝔣.inj.le (t.ge trivial : 𝔣.ι 1 ∈ _))
  obtain ⟨z, hz⟩ := AnalyticLocalRing.ex (O := OO W) (fun c : TCo D.K n => if IsNonHeckeCoordinate S c then Ser.X (OO W) c else 0) fun c => by split_ifs; exacts [Ser.X_mem c, zero_mem _]
  have this (c) : ∃ a, j a - z (Ser.X _ c) ∈ rel₀ _ n S := by
    rw [hz]; split_ifs with o
    exacts [(exists_sub_mem_of_isNonHeckeCoordinate 𝔣 o).elim fun a h => ⟨e (ultraLimitHom _ fun _ => a), by rwa [← he]⟩, ⟨0, by simp⟩]
  choose a ha using this
  obtain ⟨r, hr⟩ := AnalyticLocalRing.ex (O := OO W) a fun c (u : IsUnit _) => (Submodule.sub_mem_iff_left _ (Rep.X_mem z c)).1 (le (ha c)) (u.map j)
  have k (x) : 𝔣.ι (e.symm (r x)) - z x ∈ rel₀ _ n S := by simpa [he] using Ser.sub_mem (j.comp r) z (I := rel₀ _ n S) (by simpa [hr] using ha) x
  have fix (a) : z (𝔣.ι a) = 𝔣.ι a := he a ▸ AlgHom.congr_fun (Ser.hom_ext (z.comp j) j fun k => by rw [AlgHom.comp_apply, jX, hz]; exact if_pos (𝔣.mem k)) _
  refine ⟨e.symm.toRingHom.comp r.toRingHom, fun x m => 𝔣.inj.le (Ideal.mem_comap.2 ((Submodule.sub_mem_iff_left _ ?_).1 (k x))),
    fun a => sub_eq_zero.1 (𝔣.inj.le (by simpa [fix] using k (𝔣.ι a))), by simp [he], fun c => hz c ▸ k _⟩
  exact HeckeTwists.mem_rel₀ fun B _ _ _ g i l => rel₀_congr g (g.comp z) i (Rep.local_comp g z) (fun c o => by simp [hz, o]) l m

theorem exists_lift [IsCNL B] [IsDomain B] [IsCNL H] (ρ : _ →+* B) (π : B →+* H) (g : 𝕋 (OO W) D.K n →+* H) [IsLocalHom g] (kg : rel₀ _ n S ≤ RingHom.ker g) (comm : ∀ a, π (ρ a) = g (𝔣.ι a)) (t : TamePrime D.K → ℕ → B)
    (ht : ∀ v : TamePrime D.K, v.1 ∉ S.primes → t v 0 = 1 ∧ (∀ i, n + 1 < i → t v i = 0) ∧ ∀ i, π (t v i) = g ((uT _ D.K n).rev v i)) :
    ∃ G : _ →+* B, G.comp 𝔣.ι = ρ ∧ π.comp G = g ∧ rel₀ _ n S ≤ RingHom.ker G ∧ ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, G ((uT _ D.K n).rev v i) = t v i := by
  obtain ⟨r, ker, ret, sc, rX⟩ := exists_retract 𝔣
  choose! a ha using fun v m => exists_reversedCoeff_eq (t v) (ht v m).1 (ht v m).2.1
  let := ((ρ.comp r).comp (algebraMap (OO W) _)).toAlgebra
  let := (g.comp (algebraMap (OO W) _)).toAlgebra
  let g' : _ →ₐ[OO W] H := ⟨g, fun _ => rfl⟩
  let r' : _ →ₐ[OO W] B := ⟨ρ.comp r, fun _ => rfl⟩
  let π' : B →ₐ[OO W] H := ⟨π, fun a => (comm _).trans (congrArg g (sc a))⟩
  have : IsLocalHom g' := ⟨fun _ u => u.of_map g _⟩
  have l : IsLocalHom (algebraMap (OO W) H) := ⟨fun a u => (AnalyticLocalRing.loc (O := OO W) (B := 𝕋 (OO W) D.K n)).1 a (IsUnit.of_map g _ u)⟩
  have : IsLocalHom (algebraMap (OO W) B) := ⟨fun a u => l.1 a (π'.commutes a ▸ u.map π')⟩
  have mx {x y} (e : π x = g y) (m : y ∈ maximalIdeal _) : x ∈ maximalIdeal _ := fun u => m (IsUnit.of_map g _ (e ▸ u.map π))
  replace rX (c) := (comm _).trans ((RingHom.sub_mem_ker_iff g).1 (kg (rX c)))
  have ex (c) : ∃ x, π x = g (Ser.X _ c) ∧ (IsNonHeckeCoordinate S c → x = r' (Ser.X _ c)) ∧ ∀ v i, c = .a v i → v.1 ∉ S.primes → x = a v i := by
    by_cases o : IsNonHeckeCoordinate S c; exact ⟨_, (rX c).trans (by rw [if_pos o]), fun _ => rfl, fun v i e n => (n (o v i e)).elim⟩
    obtain ⟨v, i, rfl, m⟩ : ∃ v i, c = .a v i ∧ v.1 ∉ S.primes := by by_contra! k; exact o k
    exact ⟨a v i, reversedCoeff_injective (fun i => (map_reversedCoeff π (a v) i).symm.trans (.trans (by rw [ha v m]; exact (ht v m).2.2 i) (map_reversedCoeff g ((uT _ _ n).a v) i))) i,
      (absurd · o), by rintro _ _ ⟨⟩ _; rfl⟩
  choose x πx own off using ex
  obtain ⟨G, hG⟩ := AnalyticLocalRing.ex (O := OO W) x fun c => mx (πx c) (Ser.X_mem c)
  simp only [← hG] at πx own off
  have lG := (Ser.isLocalHom_iff G).2 fun c => mx (πx c) (Ser.X_mem c)
  refine ⟨G, RingHom.ext fun a => .trans (b := r' (𝔣.ι a)) ?_ (congrArg ρ (ret a)), congrArg AlgHom.toRingHom (Ser.hom_ext g' (π'.comp G) fun c => (πx c).symm).symm,
    rel₀_congr r' G ((Ser.isLocalHom_iff _).2 fun c => mx (rX c) (by split_ifs; exacts [Ser.X_mem c, zero_mem _])) lG own fun x m => (congrArg ρ (ker m)).trans ρ.map_zero,
    fun v m i => (map_reversedCoeff _ ((uT _ _ n).a v) i).trans (ha v m ▸ congrArg (rv · i) (funext fun i => off _ v i rfl m))⟩
  obtain ⟨e, he⟩ := 𝔣.exists_equiv
  have := Rep.local_comp G (Ser.ev (OO W) fun k => Ser.X (OO W) (𝔣.var k))
  rw [RingHom.comp_apply, he]
  exact AlgHom.congr_fun (Ser.hom_ext (G.comp (Ser.ev (OO W) fun k => Ser.X (OO W) (𝔣.var k))) (r'.comp _) fun k => by
    simp only [AlgHom.comp_apply, Ser.ev_X fun k => Ser.X_mem (𝔣.var k), own _ (𝔣.mem k)]) (e a)

end ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
