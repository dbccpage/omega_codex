import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.FrameVariables
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.Characters
import Gln.ArtinConjecture.AllFields.BaseChange.Units.FullLevel
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing
open Pat (OO ultraLimitHom)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W A B σ : Type} [CommRing W] [IsScal p W] [CommRing A] [CommRing B] {S : F.Lev} {𝔣 : RankInduction₂.Frame W 0 S}

namespace GlobalCharacters
structure IsHeckeDataOf (χ : S.LevelClassGroup →* Bˣ) (P : Dat F 0 B) : Prop where
  small : ∀ a, ¬ IsUnit ((χ a).1 - 1)
  w : P.w = 0
  δ : ∀ v g, P.δ v g 0 = χ (S.toCl g.1)
  η : ∀ v, 1 + P.η v 0 = χ (S.toCl (tau v.1))
  a : ∀ v, 1 - P.a v 0 = χ (S.toCl (frob v.1))

theorem mat_ext {x y : Mat 0 B} (h : x 0 0 = y 0 0) : x = y := Matrix.ext fun i k => by rwa [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero k]
theorem rankOne_element_ext_entry {x y : El 0 B} (h : x.y 0 0 = y.y 0 0) : x = y := El.ext (mat_ext h) (Subsingleton.elim ..)
theorem rankOne_gmul_entry (t) (x y : El 0 B) : (groupLaw₂ t x y).y 0 0 = x.y 0 0 * y.y 0 0 := by simp [orderMul_apply, cst]
theorem one_add_orderPolyShift_rankOne (t η) (y : Mat 0 B) : (1 + orderPolyShift t η y) 0 0 = 1 + η 0 := by
  rw [orderPolyShift, Fin.sum_univ_one, show opow t (y - 1) (0 : Fin 1) = 1 by first | rfl | simp]; simp
theorem dat_a (P : Sol F 0 B) (v) : 1 - P.dat.a v 0 = (P.x (frob v.1)).y 0 0 := by
  show 1 - (P.mat (frob v.1) - 1).charpoly.coeff 0 = _
  rw [Matrix.charpoly, Matrix.det_fin_one]; simp [Sol.mat, toMat_apply]
theorem rev_one (P : Dat F 0 B) (v) : (-1) ^ (0 + 1) * P.rev v (0 + 1) = 1 - P.a v 0 := by
  simp [Dat.rev, Dat.Q, RankInduction₂.poly, Polynomial.coeff_one]; ring

theorem IsHeckeDataOf.unique {χ : S.LevelClassGroup →* Bˣ} {P Q} (h : IsHeckeDataOf χ P) (k : IsHeckeDataOf χ Q) : P = Q :=
  Dat.ext (h.w.trans k.w.symm) (funext₂ fun v g => funext (Fin.forall_fin_one.2 ((h.δ v g).trans (k.δ v g).symm)))
    (funext fun v => funext (Fin.forall_fin_one.2 (add_left_cancel ((h.η v).trans (k.η v).symm))))
    (funext fun v => funext (Fin.forall_fin_one.2 (sub_right_inj.1 ((h.a v).trans (k.a v).symm))))

section
variable [IsCNL B] [Algebra W B] (hp : (p : B) ∈ maximalIdeal B)
include hp

theorem exists_char' {P : Sol F 0 B} (s : IsSol S P) (m : ∀ a, P.co a ∈ maximalIdeal B) (z : Cond.ideal W {} P.toLoc = ⊥) : ∃ χ : S.LevelClassGroup →* Bˣ, IsHeckeDataOf χ P.dat ∧
    ∀ g, (χ (S.toCl g)).1 = (P.x g).y 0 0 := by
  have z : ∀ r, Cond.Eqn W {} P.toLoc r → r = 0 := Ideal.span_eq_bot.1 z
  obtain ⟨χ, e⟩ : ∃ χ : F.G →* Bˣ, ∀ g, (χ g).1 = (P.x g).y 0 0 :=
    ⟨MonoidHom.toHomUnits ⟨⟨fun g => (P.x g).y 0 0, congrArg (·.y 0 0) s.rep.one⟩, fun g h => (congrArg (·.y 0 0) (s.rep.mul g h)).trans (rankOne_gmul_entry ..)⟩, fun _ => rfl⟩
  have sm (g) : (χ g).1 - 1 ∈ maximalIdeal B := by rw [e]; exact m (.x g (.y 0 0))
  have has := S.has_of_adic _ hp sm ((isCont_char_iff (χ := χ)).1 (by simpa [ElementCoordinate.val, e] using (s.rep.cont (.y 0 0)).add (.const (1 : B))))
    fun w o g i => Units.ext (by rw [e, s.unr g ⟨w, o, i⟩]; rfl)
  refine ⟨S.desc χ, ⟨fun a => ?_, z _ .w, fun v g => ?_, fun v => ?_, fun v => ?_⟩, fun g => ?_⟩
  · rw [← S.toCl_out a, S.desc_toCl has]; exact sm _
  all_goals rw [S.desc_toCl has, e]
  · have u : IsUnit ((P.j v).y 0 0) := isUnit_of_mem_nonunits_one_sub_self _ (by simpa [Sol.co, ElementCoordinate.val] using neg_mem (m (.j v (.y 0 0))))
    refine (sub_eq_zero.1 (z _ (.chr v g 0))).symm.trans (u.mul_left_cancel ?_)
    rw [← rankOne_gmul_entry P.t, ← s.frame, rankOne_gmul_entry, mul_comm]
  · rw [s.chart, one_add_orderPolyShift_rankOne]; rfl
  · exact dat_a P v

theorem exists_char {P : Sol F 0 B} (s : IsSol S P) (m : ∀ a, P.co a ∈ maximalIdeal B) (z : Cond.ideal W {} P.toLoc = ⊥) : ∃ χ : S.LevelClassGroup →* Bˣ, IsHeckeDataOf χ P.dat :=
  (exists_char' hp s m z).imp fun _ => And.left

variable (W) in
theorem exists_sol {χ : S.LevelClassGroup →* Bˣ} {Q} (h : IsHeckeDataOf χ Q) (ch : ∀ v, RankInduction₂.IsChar fun g => Q.δ v g 0) (z : ∀ v : TamePrime F, v.1 ∉ S.primes → ∀ i, Q.η v i = 0) :
    ∃ P : Sol F 0 B, IsSol S P ∧ (∀ a, P.co a ∈ maximalIdeal B) ∧ Cond.ideal W {} P.toLoc = ⊥ ∧ P.dat = Q := by
  have c : IsCont B fun g => (χ (S.toCl g)).1 := by
    refine ((isCont_char_iff (χ := χ)).2 fun r => ?_).comp (map_continuous S.toCl)
    obtain ⟨U, hU⟩ := Iwasawa.AdicCont.of_sub_one_mem (χ := χ) hp h.small r
    exact Filter.mem_of_superset U.mem_nhds_one hU
  simp only [h.δ] at ch
  let x (g : F.G) : El 0 B := ⟨.of fun _ _ => (χ (S.toCl g)).1, 0⟩
  have val (g) (a : ElementCoordinate 0) : a.val (x g) = (χ (S.toCl g)).1 - 1 := by
    rcases a with ⟨i, k⟩ | j
    · rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero k]; rfl
    · exact j.elim0
  have one {g} (e : S.toCl g = 1) : x g = 1 := rankOne_element_ext_entry (by simp only [x, e, map_one]; rfl)
  have hom : RankInduction₂.IsHom (0 : Fin 0 → B) x := ⟨one (map_one _), fun g h => rankOne_element_ext_entry (by rw [rankOne_gmul_entry]; simp only [x, map_mul]; rfl),
    fun a => by simp only [val, sub_eq_add_neg]; exact c.add (.const (-1 : B))⟩
  have mem (g) (a : ElementCoordinate 0) : a.val (x g) ∈ maximalIdeal B := by rw [val]; exact h.small _
  refine ⟨⟨⟨⟨0, fun _ g _ => (χ (S.toCl g.1)).1⟩, 0, fun _ g => x g.1⟩, x, Q.η, fun _ => 1⟩,
    ⟨⟨fun v _ => ch v, fun v => ⟨hom.one, fun g h => hom.mul g.1 h.1, fun a => (hom.cont a).comp continuous_subtype_val⟩, fun v g t => ⟨?_, fun j => j.elim0⟩⟩,
      hom, fun g ⟨w, o, i⟩ => one (toCl_inertia o i), fun v => mat_ext ((one_add_orderPolyShift_rankOne ..).trans (h.η v)).symm, fun v o => funext (z v o),
      fun v g => (groupMul_one ..).trans (one_groupMul ..).symm⟩, ?_, Ideal.span_eq_bot.2 ?_, IsHeckeDataOf.unique ⟨h.small, rfl, fun _ _ => rfl, h.η, dat_a _⟩ h⟩
  · rw [Matrix.det_fin_one, toMat_apply, wt_self, one_mul]; exact (ch v).tors g t
  · rintro (((_ | ⟨v, g, i⟩) | j | ⟨v, g, a⟩) | ⟨g, a⟩ | ⟨v, i⟩ | ⟨v, a⟩)
    exacts [zero_mem _, h.small _, j.elim0, mem g.1 a, mem g a,
      show Q.η v i ∈ _ by rw [Fin.fin_one_eq_zero i, eq_sub_of_add_eq' (h.η v)]; exact h.small _, by simp only [Sol.co, RankInduction₂.Rep.val_one, zero_mem]]
  · intro r (e : Cond.Eqn W _ _ r)
    cases e with
    | w => rfl
    | tri v g i k o => unfold Out at o; split_ifs at o <;> omega
    | chr => exact sub_self _
    | tors => rfl
    | wt _ _ _ _ e => cases e
    | zero => rfl
    | cut _ _ _ _ e => exact e.choose_spec.1.elim
    | half _ _ _ _ e => exact e.elim
    | tie _ _ _ _ e => exact e.elim
    | modp _ e => exact e.elim

omit hp in
theorem all_le (f : 𝒰 W F 0 →ₐ[W] B) [IsLocalHom f] :
    Cond.all W 0 {} S ≤ RingHom.ker f ↔ IsSol S ((uS W F 0).map f) ∧ Cond.ideal W {} ((uS W F 0).map f).toLoc = ⊥ := by
  rw [Cond.all, sup_le_iff, sols_le_ker, ← Ideal.map_eq_bot_iff_le_ker, Cond.map_ideal]; rfl

omit hp in
theorem dat_eq (f : 𝒰 W F 0 →ₐ[W] B) : (uT W F 0).map (f.comp (data W F 0)) = ((uS W F 0).map f).dat :=
  (congrArg (Dat.map f) map_data).trans (Sol.dat_map _ f.toRingHom).symm

theorem hecke_le [IsLocalHom (algebraMap W B)] (g : 𝕋 W F 0 →ₐ[W] B) [IsLocalHom g] (rel : rel₀ W 0 S ≤ RingHom.ker g) {χ : S.LevelClassGroup →* Bˣ}
    (h : IsHeckeDataOf χ ((uT W F 0).map g)) : hecke (Cond.all W 0 {} S) ≤ RingHom.ker g := by
  rw [rel₀_le_ker] at rel
  obtain ⟨P, s, m, z, e⟩ := exists_sol W hp h (rel.1 · 0) rel.2
  obtain ⟨f, rfl⟩ : ∃ f : 𝒰 W F 0 →ₐ[W] B, (uS W F 0).map f = P := ⟨_, Sol.map_hom m⟩
  simp only [RankInduction₂.Rep.sol_co_map, uS, RankInduction₂.Rep.sol_co_of] at m
  have := (Ser.isLocalHom_iff f).2 m
  have := RankInduction₂.Rep.local_comp f (data W F 0)
  rw [← Dat.hom_map g, ← e, ← dat_eq, Dat.hom_map]
  exact fun _ h => (all_le f).2 ⟨s, z⟩ h
end

theorem exists_quot (I : Ideal (Ser W σ)) [c : IsCNL (Ser W σ ⧸ I)] : ∃ (B : Type) (_ : CommRing B) (_ : Algebra W B) (_ : IsCNL B) (f : Ser W σ →ₐ[W] B),
    IsLocalHom f ∧ IsLocalHom (algebraMap W B) ∧ (p : B) ∈ maximalIdeal B ∧ RingHom.ker f = I := by
  have lo := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have sc : IsLocalHom (algebraMap W (Ser W σ ⧸ I)) := ⟨fun a u => (AnalyticLocalRing.loc (O := W) (B := Ser W σ)).1 a (lo.1 _ u)⟩
  exact ⟨_, _, _, c, Ideal.Quotient.mkₐ W I, ⟨lo.1⟩, sc, fun u => IsScal.p_mem (O := W) (sc.1 _ (by rwa [map_natCast])), I.mk_ker⟩

variable (W S) in
theorem exists_univ (ne : Cond.all W 0 {} S ≠ ⊤) : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (g : 𝕋 W F 0 →+* B) (χ : S.LevelClassGroup →* Bˣ), IsLocalHom g ∧
    (p : B) ∈ maximalIdeal B ∧ RingHom.ker g ≤ hecke (Cond.all W 0 {} S) ∧ rel₀ W 0 S ≤ RingHom.ker g ∧ IsHeckeDataOf χ ((uT W F 0).map g) := by
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have := isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.factor_surjective (show sols W 0 S ≤ Cond.all W 0 {} S from le_sup_left))
  obtain ⟨B, _, _, c, f, _, _, hp, e⟩ := exists_quot (Cond.all W 0 {} S)
  obtain ⟨s, z⟩ := (all_le f).1 e.ge
  obtain ⟨χ, h⟩ := exists_char hp s (fun a => by rw [RankInduction₂.Rep.sol_co_map]; exact fun u => RankInduction₂.Rep.universalSolution_coord_mem_maximalIdeal a (IsUnit.of_map f _ u)) z
  have lo := RankInduction₂.Rep.local_comp f (data W F 0)
  have r : (∀ v i, RankInduction₂.IsChar fun g => ((uS W F 0).map f).dat.δ v g i) ∧ ∀ v : TamePrime F, v.1 ∉ S.primes → ∀ i, ((uS W F 0).map f).dat.η v i = 0 :=
    ⟨s.chr, fun v h => congrFun (s.η_zero v h)⟩
  rw [← dat_eq] at h r
  exact ⟨B, _, c, (f.comp (data W F 0)).toRingHom, χ, ⟨lo.1⟩, hp, fun _ h => e.le h, (rel₀_le_ker (f.comp (data W F 0))).2 r, h⟩

include p in
theorem isCNL_quotient_of_finite_generators {τ : Type} [Finite τ] {I : Ideal (Ser W σ)} (ne : I ≠ ⊤) (j : Ser W τ →ₐ[W] Ser W σ) (h : ∀ i, ∃ x, j x - Ser.X W i ∈ I) : IsCNL (Ser W σ ⧸ I) := by
  choose x hx using h
  obtain ⟨e, he⟩ := AnalyticLocalRing.ex (O := W) x fun i (u : IsUnit _) => (Submodule.sub_mem_iff_left _ (Ser.X_mem i)).1 (le_maximalIdeal ne (hx i)) (u.map j)
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have := RankInduction₂.Rep.isCompleteNoetherianLocal_series_of_finite (O := W) (σ := τ)
  exact isCNL_of_surjective_of_nontrivial ((Ideal.Quotient.mk I).comp j.toRingHom) (Ideal.Quotient.mk_surjective.forall.2 fun r =>
    ⟨e r, Ideal.Quotient.eq.2 (Ser.sub_mem (j.comp e) (.id W _) (fun i => by rw [AlgHom.comp_apply, he]; exact hx i) r)⟩)

theorem η_rel {v : TamePrime F} (m : v.1 ∉ S.primes) (i) : (uT W F 0).η v i ∈ rel₀ W 0 S := by
  simp only [rel₀, Ser.cut, Ideal.mem_iInf]
  exact fun _ _ _ _ _ _ h => congrFun (h.2 v m) i

variable (ρ : RankOneLetters.Root 𝔣) (g : 𝕋 (OO W) F 0 →+* B)

theorem val_loc (rel : rel₀ (OO W) 0 S ≤ RingHom.ker g) (v : WildPrime F) (a : Dec v.1) : g (ρ.val (S.loc v.1.place a.1)) = g ((uT (OO W) F 0).δ v a 0) := by
  have : ρ.δ (NumberedRoots.wildProjection S _) = 𝔣.y.δ 0 (NumberedRoots.wildProjection S _) := ρ.wild (S.loc v.1.place a.1)
  rw [NumberedRoots.wildProjection_loc] at this
  rw [RankOneLetters.Root.val, this]; exact (RingHom.sub_mem_ker_iff g).1 (rel (𝔣.δ v a 0))

theorem val_φ (v : Sh.Tame S) : g (ρ.val v.φ) = 1 - g ((uT (OO W) F 0).a ⟨v.1.1, v.2⟩ 0) := by
  rw [RankOneLetters.Root.val, ρ.φ, (𝔣.s v 0).trans (rev_one _ _), g.map_sub, g.map_one]

theorem val_τ (v : Sh.Tame S) : g (ρ.val v.τ) = 1 + g ((uT (OO W) F 0).η ⟨v.1.1, v.2⟩ 0) := by
  show g.comp (NumberedRoots.inc 𝔣) (ρ.δ v.τ).1 = _
  rw [ρ.τ, RingHom.map_add, RingHom.map_one, ← 𝔣.η]; rfl

theorem art_loc_eq_toCl (v : WildPrime F) (a : Dec v.1) : S.art (S.loc v.1.place a.1) = S.toCl a.1 := S.artin_loc (S.isLevel.2 v.2) a.1 a.2
theorem art_phi_eq_toCl_frob (v : Sh.Tame S) : S.art v.φ = S.toCl (frob v.1.1) := S.artin_loc (S.mem_primes.1 v.1.2) _ (frob_mem _)
theorem art_tau_eq_toCl_tau (v : Sh.Tame S) : S.art v.τ = S.toCl (tau v.1.1) := S.artin_loc (S.mem_primes.1 v.1.2) _ (tau_mem v.2)

open scoped ArtinAllFields.EF.RankInduction₂.Fr in
theorem exists_hom [IsLocalHom g] : ∃ ψ : S.H →* Bˣ, (∀ a, ¬ IsUnit ((ψ a).1 - 1)) ∧ ∀ a, (ψ a).1 = g (ρ.val a) := by
  obtain ⟨e, h⟩ := RankInduction₂.Fr.frame_equiv 𝔣
  have : IsLocalHom 𝔣.ι := ⟨fun a u => by rwa [h, isUnit_map_iff, isUnit_map_iff] at u⟩
  have l : IsLocalHom ((g.comp 𝔣.ι).comp (RankInduction₂.Fr.const _)) := inferInstance
  exact ⟨(Units.map ((g.comp 𝔣.ι).comp (RankInduction₂.Fr.const _)).toMonoidHom).comp ρ.δ,
    fun a u => ρ.small a (l.1 _ (by rw [RingHom.map_sub, RingHom.map_one]; exact u)), fun _ => rfl⟩

variable {ρ g}

theorem glob_mono {f : 𝕋 (OO W) F 0 →+* A} (h : ρ.IsGlob g) (le : RingHom.ker g ≤ RingHom.ker f) : ρ.IsGlob f := by
  have k (a b) (e : g a = g b) : f a = f b := (RingHom.sub_mem_ker_iff f).1 (le ((RingHom.sub_mem_ker_iff g).2 e))
  refine ⟨fun a m => (k _ _ ((h.unit a m).trans g.map_one.symm)).trans f.map_one, fun v m => ?_⟩
  rw [← f.map_one, ← f.map_sub]; apply k; rw [g.map_sub, g.map_one]; exact h.frob v m

theorem val_eq_character_artin [IsCNL B] [IsLocalHom g] (hp : (p : B) ∈ maximalIdeal B) (dp : S.IsDeep) (rel : rel₀ (OO W) 0 S ≤ RingHom.ker g) {χ : S.LevelClassGroup →* Bˣ}
    (h : IsHeckeDataOf χ ((uT (OO W) F 0).map g)) : ∀ a, g (ρ.val a) = (χ (S.art a)).1 := by
  obtain ⟨ψ, sm, e⟩ := exists_hom ρ g
  have iff (a) : a ∈ ψ.eqLocus (χ.comp S.art.toMonoidHom) ↔ g (ρ.val a) = (χ (S.art a)).1 := by rw [← e]; exact Units.ext_iff
  have all := NumberedRoots.mem_of_gens dp _ (NumberedRoots.closed_eq hp (χ := ψ) (ψ := χ.comp S.art.toMonoidHom) sm fun _ => h.small _)
  simp only [iff] at all
  exact all (fun v a => by rw [val_loc ρ g rel, art_loc_eq_toCl]; exact h.δ v a) fun v s => by
    cases s
    · rw [show NumberedRoots.gen v false = v.φ from rfl, val_φ, art_phi_eq_toCl_frob]; exact h.a ⟨_, v.2⟩
    · rw [show NumberedRoots.gen v true = v.τ from rfl, val_τ, art_tau_eq_toCl_tau]; exact h.η ⟨_, v.2⟩

theorem glob_of [IsCNL B] [IsLocalHom g] (hp : (p : B) ∈ maximalIdeal B) (dp : S.IsDeep) (U : S.HasSplitArtinAndInjectiveUnits) (rel : rel₀ (OO W) 0 S ≤ RingHom.ker g) {χ : S.LevelClassGroup →* Bˣ}
    (h : IsHeckeDataOf χ ((uT (OO W) F 0).map g)) : ρ.IsGlob g := by
  have all := val_eq_character_artin (ρ := ρ) hp dp rel h
  exact ⟨fun a m => by rw [all, S.mem_U.1 m, χ.map_one]; rfl, fun v _ => by rw [all, U.artin_section]; exact (h.a v).symm⟩

variable [IsScal p (OO W)] (h : ρ.IsGlob g) (rel : rel₀ (OO W) 0 S ≤ RingHom.ker g) (w : g (uT (OO W) F 0).w = 0)
include h rel w

theorem of_glob [IsLocalHom g] (U : S.HasSplitArtinAndInjectiveUnits) : ∃ χ : S.LevelClassGroup →* Bˣ, IsHeckeDataOf χ ((uT (OO W) F 0).map g) := by
  obtain ⟨ψ, sm, e⟩ := exists_hom ρ g
  obtain ⟨χ, hχ⟩ : ∃ χ : S.LevelClassGroup →* Bˣ, ∀ c, χ c = ψ (S.sec c) := ⟨ψ.comp S.sec.toMonoidHom, fun _ => rfl⟩
  have key {a c x} (k : S.art a = c) (l : g (ρ.val a) = x) : x = (χ c).1 := by
    rw [hχ, ← l, ← e, ← Units.ext_iff, ← div_eq_one, ← ψ.map_div, Units.ext_iff, e]
    exact h.unit _ (S.mem_U.2 (by rw [map_div, U.artin_section, k, div_self']))
  have τ (v) := key (art_tau_eq_toCl_tau v) (val_τ ρ g v)
  have φ (v) := key (art_phi_eq_toCl_frob v) (val_φ ρ g v)
  refine ⟨χ, fun c => hχ c ▸ sm _, w, fun v a => key (art_loc_eq_toCl v a) (val_loc ρ g rel v a), fun v => ?_, fun v => ?_⟩ <;> by_cases m : v.1 ∈ S.primes
  · exact τ ⟨⟨v.1, m⟩, v.2⟩
  · rw [show S.toCl (tau v.1) = 1 from toCl_inertia (mt S.mem_primes.2 m) (isTau_tau v.2).1.1.1, χ.map_one]
    exact add_eq_left.2 (rel (η_rel m 0))
  · exact φ ⟨⟨v.1, m⟩, v.2⟩
  · rw [hχ, e]; exact (h.frob v m).symm

theorem isCNL_quotient_ker_rank_one [Nontrivial B] : IsCNL (𝕋 (OO W) F 0 ⧸ RingHom.ker g) := by
  obtain ⟨e, he⟩ := RankInduction₂.Fr.frame_equiv 𝔣
  suffices ∀ i, g (Ser.X _ i) ∈ (g.comp 𝔣.ι).range from isCNL_quotient_of_finite_generators (RingHom.ker_ne_top g) (Ser.ev (OO W) fun k => Ser.X (OO W) (𝔣.var k))
    fun i => (this i).elim fun x k => ⟨e x, by rw [← he]; exact (RingHom.sub_mem_ker_iff g).2 k⟩
  have val {a x} (k : g (ρ.val a) = x) : x ∈ (g.comp 𝔣.ι).range := ⟨_, k⟩
  generalize (g.comp 𝔣.ι).range = R at val
  have zero {x} (k : x = 0) : x ∈ R := k ▸ R.zero_mem
  have add {x} (k : 1 + x ∈ R) : x ∈ R := (add_mem_cancel_left R.one_mem).1 k
  have sub {x} (k : 1 - x ∈ R) : x ∈ R := by simpa only [sub_sub_cancel] using R.sub_mem R.one_mem k
  rintro ((_ | ⟨v, a, i⟩) | ⟨v, i⟩ | ⟨v, i⟩)
  · exact zero w
  all_goals rw [Fin.fin_one_eq_zero i]
  · refine add ?_; rw [← g.map_one, ← g.map_add]; exact val (val_loc ρ g rel v a)
  all_goals by_cases m : v.1 ∈ S.primes
  exacts [add (val (val_τ ρ g ⟨⟨v, m⟩, v.2⟩)), zero (rel (η_rel m 0)), sub (val (val_φ ρ g ⟨⟨v, m⟩, v.2⟩)), sub (val (h.frob v m))]
end GlobalCharacters

theorem Root.all_iff [IsScal p (OO W)] (ρ : RankOneLetters.Root 𝔣) (dp : S.IsDeep) (full : S.Full) (g : 𝕋 (OO W) F 0 →+* A) :
    hecke (Cond.all (OO W) 0 {} S) ≤ RingHom.ker g ↔ rel₀ (OO W) 0 S ≤ RingHom.ker g ∧ g (uT (OO W) F 0).w = 0 ∧ ρ.IsGlob g := by
  obtain s | _ := subsingleton_or_nontrivial A
  · exact iff_of_true (fun _ _ => s.elim ..) ⟨fun _ _ => s.elim .., s.elim .., fun _ _ => s.elim .., fun _ _ => s.elim ..⟩
  have U := BaseChange₃.UnitsAndCharacters.hypU full
  refine ⟨fun le => ?_, fun ⟨rel, w, h⟩ => ?_⟩
  · obtain ⟨B, _, _, f, χ, _, hp, l, rel, h⟩ := GlobalCharacters.exists_univ (OO W) S fun e => RingHom.ker_ne_top g (top_unique fun _ _ => le (e.ge trivial))
    exact ⟨rel.trans (l.trans le), le (l h.w), GlobalCharacters.glob_mono (GlobalCharacters.glob_of hp dp U rel h) (l.trans le)⟩
  · have := GlobalCharacters.isCNL_quotient_ker_rank_one h rel w
    obtain ⟨B, _, _, _, f, lo, _, hp, e⟩ := GlobalCharacters.exists_quot (RingHom.ker g)
    have : IsLocalHom f.toRingHom := ⟨lo.1⟩
    obtain ⟨χ, k⟩ := GlobalCharacters.of_glob (GlobalCharacters.glob_mono (f := f.toRingHom) h e.ge) (rel.trans e.ge) (e.ge w) U
    exact (GlobalCharacters.hecke_le hp f (rel.trans e.ge) k).trans e.le

theorem Root.val_sec [IsScal p (OO W)] (ρ : RankOneLetters.Root 𝔣) (dp : S.IsDeep) (full : S.Full) [IsCNL B] (hp : (p : B) ∈ maximalIdeal B) (g : 𝒰 (OO W) F 0 →+* B) [lo : IsLocalHom g]
    (ker : Cond.all (OO W) 0 {} S ≤ RingHom.ker g) (a) : g (data (OO W) F 0 (ρ.val (S.sec (S.toCl a)))) = g ((uS (OO W) F 0).mat a 0 0) := by
  obtain ⟨_, f, rfl⟩ : ∃ (_ : Algebra (OO W) B) (f : 𝒰 (OO W) F 0 →ₐ[OO W] B), f.toRingHom = g :=
    let i := (g.comp (algebraMap (OO W) _)).toAlgebra; ⟨i, ⟨g, fun _ => rfl⟩, rfl⟩
  have : IsLocalHom f := ⟨lo.1⟩
  obtain ⟨s, z⟩ := (GlobalCharacters.all_le f).1 ker
  obtain ⟨χ, h, e⟩ := GlobalCharacters.exists_char' hp s (fun a => by rw [RankInduction₂.Rep.sol_co_map]; exact fun u => RankInduction₂.Rep.universalSolution_coord_mem_maximalIdeal a (IsUnit.of_map f _ u)) z
  have : IsLocalHom (f.comp (data (OO W) F 0)).toRingHom := ⟨(RankInduction₂.Rep.local_comp f (data (OO W) F 0)).1⟩
  rw [← GlobalCharacters.dat_eq] at h
  refine (GlobalCharacters.val_eq_character_artin (ρ := ρ) hp dp ((ρ.all_iff dp full (f.comp (data (OO W) F 0)).toRingHom).1 fun _ m => ker m).1 h _).trans ?_
  rw [(BaseChange₃.UnitsAndCharacters.hypU full).artin_section, e, Sol.mat, toMat_apply, Gal.wt, Fin.prod_univ_zero, one_mul]; rfl

end ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
