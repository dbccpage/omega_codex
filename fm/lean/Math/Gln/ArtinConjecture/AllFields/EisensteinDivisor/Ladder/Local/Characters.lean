import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Local.Algebra
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolVanishingDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinLadder.Lo
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R R' : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing R']
  {n : ℕ} {S : F.Lev} {Th : Theory E O} (x : Pt O (S.Tor (n + 1)) R) {v : F.Prime} {i k : Fin (n + 1)}

def globalCharacter (i : Fin (n + 1)) : F.G →* R := (Units.coeHom R).comp (x.chr.comp ((S.glob i).comp S.toCl).toMonoidHom)
theorem globalCharacter_apply (i g) : globalCharacter x i g = x.chr (S.glob i (S.toCl g)) := rfl
def localChar (v : F.Prime) (i : Fin (n + 1)) : Dec v →* R := (Units.coeHom R).comp (x.chr.comp ((S.emb i).toMonoidHom.comp
  (.mk' (fun g => S.loc v.place g.1) fun a b => S.loc_mul ⟨a.2, a.1.2⟩ ⟨b.2, b.1.2⟩)))

variable (O S) in
def rat (i k : Fin (n + 1)) : F.G →* S.𝔸 O (n + 1) :=
  (Units.coeHom _).comp ((univChar O _).comp ((S.glob i / S.glob k).comp S.toCl).toMonoidHom)
theorem rat_apply (g) : rat O S i k g = of O (S.glob i (S.toCl g) / S.glob k (S.toCl g)) := congrArg (of O) (Fld.Lev.Sd.glob_div i k _)
theorem rat_mul (i k g) : x (rat O S i k g) * globalCharacter x k g = globalCharacter x i g := by
  rw [rat_apply, ← Pt.coe_chr, globalCharacter_apply, globalCharacter_apply, ← Units.val_mul, ← map_mul, div_mul_cancel]
theorem rat_inv (g) : rat O S i k g⁻¹ = rat O S k i g := by rw [rat_apply, rat_apply, map_inv, map_inv, map_inv, inv_div_inv]
theorem zp_of_eq_rat (g) : ((Pt.univ O (S.Tor (n + 1))).pull (S.glob i / S.glob k)).zp (of ℤ_[p] (S.toCl g)) = rat O S i k g := by
  rw [← Pt.coe_chr, Pt.character_padicIntPoint, Pt.chr_pull]; rfl

section
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
theorem of_sub_one (g : G) : of O g - 1 ∈ maximalIdeal (Iwasawa O G) := by simp [Iwasawa.isUnit_iff]
theorem p_mem_max : (p : Iwasawa O G) ∈ maximalIdeal (Iwasawa O G) := PComplete.mem_maximalIdeal p _
include p in
theorem isCont_of : IsCont (Iwasawa O G) fun g => (univChar O G g).1 := isCont_char_iff.2 fun m => by
  obtain ⟨U, hU⟩ := AdicCont.of_sub_one_mem (χ := univChar O G) p_mem_max of_sub_one m
  exact Filter.mem_of_superset U.mem_nhds_one hU
end

theorem chr_emb_sub_one_mem_map_IU {a : S.H} (ha : a ∈ S.U) (i) : (x.chr (S.emb i a) : R) - 1 ∈ (S.GlobalCharacterIdeal O i).map x := by
  rw [GlobalCharacterIdeal, Pt.map_augIdeal]; exact Ideal.subset_span ⟨_, ⟨a, ha, rfl⟩, rfl⟩

variable (S) in
def tl (j : Fin n) : S.H →* S.Tor (n + 1) := S.torusElementOfFamily fun _ => Finset.Ici j.succ
theorem tl_eq_ite (j : Fin n) (a : S.H) : tl S j a = fun i => if j.succ ≤ i then a else 1 := by simp [tl, torusElementOfFamily_const]
theorem chr_tl_eq_prod (j : Fin n) (a : S.H) : (x.chr (tl S j a) : R) = ∏ i ∈ Finset.Ici j.succ, (x.chr (S.emb i a) : R) := by
  rw [← Units.coe_prod, ← map_prod, tl_eq_ite]
  congr 2
  funext i; simp [Fld.Lev.Sd.emb_apply]

theorem prod_sub_one {α : Type} {s : Finset α} {f : α → R} {J : Ideal R} (h : ∀ i ∈ s, f i - 1 ∈ J) : ∏ i ∈ s, f i - 1 ∈ J := by
  simp only [← Ideal.Quotient.mk_eq_one_iff_sub_mem, map_prod] at h ⊢
  exact Finset.prod_eq_one h

theorem fam_le_iff {j : Fin n} {J : Ideal R} :
    (S.famIdeal O fun _ => Finset.Ici j.succ).map x ≤ J ↔ ∀ a ∈ S.U, (x.chr (tl S j a) : R) - 1 ∈ J := by
  rw [famIdeal, Pt.map_augIdeal, Ideal.span_le, Set.image_subset_iff, Set.image_subset_iff]; rfl

theorem fam_le_eis (j : Fin n) : (S.famIdeal O fun _ => Finset.Ici j.succ).map x ≤ (S.eis O _).map x := (fam_le_iff x).2 fun a ha => by
  rw [chr_tl_eq_prod]; exact prod_sub_one fun i _ => Ideal.map_mono (IU_le_eis_ideal i) (chr_emb_sub_one_mem_map_IU x ha i)

theorem locPoly_map (f : R →+* R') (w g) : S.locPoly (x.map f) w g = (S.locPoly x w g).map f := by simp [locPoly, Polynomial.map_prod]

theorem eq_of_local (ω : F.G →* R) (ker : ∀ g : F.G, ↑g ∈ pKer S → ω g = 1) (δ : S.H →* R)
    (h : ∀ v ∈ S.primes, ∀ g ∈ Dec v, ω g = δ (S.loc v.place g)) {a g} (e : S.art a = S.toCl g) : ω g = δ a := by
  have d : ∀ g, ω g = (S.desc ω.toHomUnits (S.toCl g)).1 := fun g => by
    rw [S.desc_toCl (has_of_pKer _ fun g hg => Units.ext (ker g hg))]; rfl
  obtain ⟨b, hb, rfl⟩ := S.exists_prod_loc a
  rw [d, ← e, map_prod, map_prod, map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [S.artin_loc (S.mem_primes.1 v.2) ⟨_, (hb v).2⟩ (hb v).1, ← d]
  exact h v v.2 _ (hb v).1

variable {𝔰 : Ideal (S.𝔸 O (n + 1))}

theorem link (h : IsChainPt 𝔰) (c : i < k) (z : S.zeta ∈ S.ratios 𝔰 i k) : S.IsLink (S.ratios 𝔰 i k) ∧ i.1 + 1 = k.1 := by
  obtain ⟨l, -, h1, h2⟩ := h.seed.seed k (by omega)
  obtain rfl := h2 i c z
  obtain ⟨m, hm⟩ : ∃ m : Fin (n + 1), m.1 + 1 = k.1 := ⟨⟨k - 1, by omega⟩, by dsimp; omega⟩
  exact ⟨h1, h2 m (by omega) (h.chain m k hm) ▸ hm⟩

theorem p_mem_ratios (h : IsChainPt 𝔰) : (p : S.Λ) ∈ S.ratios 𝔰 i k := by
  rw [Ideal.mem_comap, map_natCast]; exact h.seed.eis_le p_mem_eis

theorem not_collides (h : IsChainPt 𝔰) (c : i < k) : ∀ w ∈ S, ¬ S.Collides (S.ratios 𝔰 i k) w := fun w hw col => by
  have := h.seed.prime
  obtain ⟨u, hu, d⟩ := BaseChange₃.exists_deep h.large.toFull
  exact (link h c (BaseChange₃.zeta_mem_of_collides ⟨u, hu, d.1.not_mem_pPlaces⟩ (p_mem_ratios h) hw col)).1.free w hw col

variable [IsLocalRing R]

def residualChar (i : Fin (n + 1)) : F.G →* ResidueField R := globalCharacter (x.map (residue R)) i
theorem residualChar_ne (i g) : residualChar x i g ≠ 0 := Units.ne_zero _
theorem rat_residualChar (i k g) : residue R (x (rat O S i k g)) * residualChar x k g = residualChar x i g := rat_mul (x.map (residue R)) i k g

variable {x}
theorem eis_le_ker (h : S.IsSeedPt x.centre) : S.eis O _ ≤ RingHom.ker (x.map (residue R)) :=
  fun _ ha => (residue_eq_zero_iff _).2 (h.eis_le ha)

theorem res_localChar (hU : S.HasSplitArtinAndInjectiveUnits) (h : S.IsSeedPt x.centre) (hv : v ∈ S.primes) (i) (g : Dec v) : residue R (localChar x v i g) = residualChar x i g := by
  have := IU_le_ker_iff.1 ((IU_le_eis_ideal i).trans (eis_le_ker h)) (S.loc v.place g.1 / S.sec (S.toCl g)) (by
    rw [mem_U, map_div, hU.artin_section, S.artin_loc (S.mem_primes.1 hv) _ g.2, div_self'])
  rw [map_div, map_div, div_eq_one] at this
  exact congrArg Units.val this

theorem exists_distinct (h : IsChainPt x.centre) (hv : v ∈ S.primes) : ∃ g : Dec v, Function.Injective fun i => residualChar x i g := by
  have key : ∀ i k, i < k → ∃ g : Dec v, ∀ m, 0 < m → residualChar x i g ^ m ≠ residualChar x k g ^ m := fun i k c => by
    by_contra! H
    refine not_collides h c _ (S.mem_primes.1 hv) fun g hg => ?_
    obtain ⟨m, m0, e⟩ := H ⟨g, hg⟩
    rw [← rat_residualChar x i k, mul_pow, mul_eq_right₀ (pow_ne_zero _ (residualChar_ne _ _ _))] at e
    have := eq_one_of_pow (p := p) (x.map (residue R)) ((map_natCast _ p).symm.trans (eis_le_ker h.seed p_mem_eis))
      (a := rat O S i k g) (of_sub_one _) m0 e
    rw [Ideal.mem_comap, Ideal.mem_comap, ← residue_eq_zero_iff]
    simp only [RingHom.map_sub, RingHom.map_one, zp_of_eq_rat]
    exact sub_eq_zero.2 this
  exact exists_injective (fun i => (residualChar x i).comp (Dec v).subtype) fun i k ne =>
    ne.lt_or_gt.elim (key i k) fun c => (key k i c).imp fun g h m m0 => (h m m0).symm

theorem not_mem_sq (P : Th.ComplexesTheorems) (hS : S.Large) (h : IsSheet Th x) {a : Fin n → S.H} (ha : ∀ j, S.IsChartUnit x.centre j.succ (a j)) (j) :
    (x.chr (tl S j (a j)) : R) - 1 ∉ maximalIdeal R ^ 2 := fun m => by
  obtain ⟨B, _, _, x, π, hx, su, ker, rfl⟩ := h
  have := IsLocalHom.of_surjective π su
  rw [Pt.centre_map] at ha
  rw [Pt.coe_chr_map, ← π.map_one, ← map_sub, ← map_maximalIdeal_of_surjective π su, ← Ideal.map_pow, ← Ideal.mem_comap,
    Ideal.comap_map_of_surjective' π su, ker, chr_tl_eq_prod, Finset.Ici_eq_cons_Ioi, Finset.prod_cons] at m
  refine (P.regular hS hx ha (Set.Ioi j.succ)).2 j.succ (lt_irrefl j.succ) ?_
  have k : ∀ {J : Ideal B} {u v : B}, u * v - 1 ∈ J → v - 1 ∈ J → u - 1 ∈ J := fun {J u v} a b => by
    convert sub_mem a (J.mul_mem_left u b) using 1; ring
  rw [Fin.cons_succ]
  refine k (SetLike.le_def.1 (sup_le le_sup_right (le_sup_left.trans le_sup_left)) m) (prod_sub_one fun i hi => Ideal.mem_sup_left ?_)
  refine SetLike.le_def.1 (sup_le_sup_left (Ideal.span_mono ?_) _) (P.globalCharacterIdeal_le_sup_span hS hx.near ha i (chr_emb_sub_one_mem_map_IU x (ha j).1 i))
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨l.succ, (Finset.mem_Ioi.1 hi).trans_le hl, Fin.cons_succ _ _ _⟩
end ArtinAllFields.EisensteinLadder.Lo
