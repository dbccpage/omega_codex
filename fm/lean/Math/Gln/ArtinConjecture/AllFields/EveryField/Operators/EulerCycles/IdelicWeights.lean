import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.ArtinMap
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.WildCharacter
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.CyclotomicCharacters
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ThetaDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.EulerCycleRatio.RatioDeterminant
open Filter Topology Function ArtinAllFields.Cx ArtinAllFields.Cx.Lc IsLocalRing
open ArtinSoluble (QPlace Place ofAbsGaloisRat toAbsoluteGalois GQ)
open MC (𝕆 Ints)
open scoped MC
open ArtinSoluble.L.Op.Cl (algebraicIdeleCharacter)
variable {p n : ℕ} [hp : Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {K F : Fld E} (𝔫 : Sh.Num F) {S : F.Lev} {B : ArtinSoluble.L.Base p} {O : Type} [CommRing O]
  {𝔈 : ArtinSoluble.L.Loc.Curve p} {Q : ArtinSoluble.L.Op.Quad p B.F₀ 𝔈} [Algebra B.F₀ 𝔫.fld] {M : ∀ v : B.PrimesAboveP F.K, ArtinSoluble.L.Loc.Model 𝔈 v.K} (𝔰 : Stage Q 𝔫.fld M)

theorem ofQ_wild {P : QPlace} : Place.ofQ p P ∈ ArtinSoluble.pPlaces p ↔ P.char = p := (Eq.congr_left (char_ofQ P)).trans Germ.const_inj

def sd : Side p 𝔫.fld := 𝔫.X

theorem part_inc (v u) : part {𝔰.X.pl v} (𝔰.X.inc v u) = 𝔰.X.inc v u := by rw [𝔰.X.inc_eq, part_eq, evU_idele]

variable (fx : ∀ w ∈ S, w.IsFixed)
include fx

theorem isClassical [Algebra ℤ_[p] O] {δ : Fin (n + 1) → S.H →* Oˣ} {𝒱 : ArtinSoluble.L.Loc.Weight (n + 1)} (wt : ∀ i, 𝒱.wt i = n - 2 * i.1) {e : ℕ}
    (h : ∀ w ∈ ArtinSoluble.pPlaces p, ∀ g ∈ w.I ⊓ F.G, ∀ i,
      ((δ i (S.loc w g)).1 * algebraMap ℤ_[p] O ↑(ArtinSoluble.eps p g ^ ((if w ∈ E.P then 1 else -1) * (2 * i.1 - n) : ℤ))) ^ p ^ e = 1) :
    IsClassical 𝔰 (sd 𝔫) (lv 𝔫 S) (fun i => (δ i).comp (lc 𝔫 S)) 𝒱 0 := by
  have lev : IsLev p (lv 𝔫 S) := 𝔫.isLev S 0
  refine ⟨fun v i => ?_, fun i => smooth_of (f := ((δ i).comp (lc 𝔫 S)).comp (part (lv 𝔫 S \ wild p _)))
    (near_part (f := (δ i).comp (lc 𝔫 S)) (g := 1) lev.1.diff fun v m => (near_tame (lc 𝔫 S) m.2).mono fun a e => by simp [e])⟩
  filter_upwards [((map_continuous (𝔰.X.inc v)).tendsto' 1 1 (map_one _)).eventually (near_unit.and (Sh.FixedFieldPlaces.pows_nhds (Set.finite_singleton (𝔰.X.pl v)) (p ^ e)))]
    with u ⟨unit, y, k⟩
  replace k : 𝔰.X.inc v u = part {𝔰.X.pl v} y ^ p ^ e := by rw [← map_pow, k, part_inc, part_inc]
  have wd := LocallyAlgebraicSpan.place_mem_wild 𝔰 v
  obtain ⟨P, eP⟩ := un_surjective 𝔫 (𝔰.X.pl v)
  simp only [k, ← eP] at wd unit ⊢
  obtain ⟨w, r, -, I, -⟩ := ArtinSoluble.L.Op.CentralCharacterReciprocity.exists_W (K := 𝔫.fld) P (evU (un 𝔫 P) y)
  obtain ⟨-, l, r⟩ := of_weil 𝔫 fx (lev.2 wd) r
  have u1 : ‖(evU (un 𝔫 P) y).val‖ = 1 := by
    have : Valued.v (evU (un 𝔫 P) (part {un 𝔫 P} y ^ p ^ e)).val = 1 := unit (un 𝔫 P)
    rw [map_pow, evalUnits_part, if_pos (Set.mem_singleton _)] at this
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (p ^ e)), ← norm_pow]
    exact (Valued.toNormedField.norm_le_one_iff.2 this.le).antisymm (Valued.toNormedField.one_le_norm_iff.2 this.ge)
  have c : -𝒱.wt (if un 𝔫 P ∈ (sd 𝔫).P then i else i.rev) = (if Place.ofQ p P ∈ E.P then 1 else -1) * (2 * i.1 - n) := by
    have : un 𝔫 P ∈ (sd 𝔫).P ↔ _ := 𝔫.mem_P P
    have l := i.val_rev
    simp only [this, wt]; split_ifs <;> omega
  rw [← mul_inv_eq_one, Pi.zero_apply, add_zero, ← zpow_neg, c]
  have h := h _ (ofQ_wild.2 ((un_mem_wild_iff_char_eq 𝔫 hp.out).1 wd)) (weil 𝔫 w).1 ⟨Place.ofAbsGaloisRat_mem_I_ofQ.2 (I u1), (weil 𝔫 w).2⟩ i
  have ε : eps p .univ O (part {un 𝔫 P} y) = Units.map (algebraMap ℤ_[p] O).toMonoidHom (F.ε (weil 𝔫 w)) := by rw [← eps_eq 𝔫 r]; rfl
  rw [map_pow, map_pow, ← zpow_natCast (eps _ _ _ _), zpow_comm, zpow_natCast, ← mul_pow, MonoidHom.comp_apply, l, ε, ← map_zpow]
  exact Units.ext h

set_option maxHeartbeats 400000 in
theorem eventually_eq_algebraicCharacter (π : ∀ v (x : 𝔫.fld), (𝔰.X.π v (algebraMap 𝔫.fld _ x) : PadicAlgCl p) = B.j (toAbsoluteGalois p v.emb x.1)) (le : F ≤ K) {k χ} (h : WildLevelCharacter.HasSides B K k χ)
    (ψ : S.LevelClassGroup →* ℂ_[p]) (e : ∀ g, ψ (S.toCl g) = algebraMap _ _ (χ (Fld.res le g))) : ∀ᶠ a in 𝓝 1, ψ (rc 𝔫 S a) = algebraicIdeleCharacter 𝔰.X (fun σ => k (ArtinSoluble.L.side σ.2)) a := by
  have lev : IsLev p (lv 𝔫 S) := 𝔫.isLev S 0
  have cg w {a b} (e : ∀ v ∈ wild p 𝔫.fld, evU v a = evU v b) : algebraicIdeleCharacter 𝔰.X w a = algebraicIdeleCharacter 𝔰.X w b := by
    rw [ArtinSoluble.L.Op.Cl.algebraicIdeleCharacter_eq_prod, ArtinSoluble.L.Op.Cl.algebraicIdeleCharacter_eq_prod]
    refine Finset.prod_congr rfl fun v _ => congrArg _ (Units.ext (show 𝔰.X.π v a = 𝔰.X.π v b from ?_))
    rw [LocallyAlgebraicSpan.π_eq, LocallyAlgebraicSpan.π_eq]; exact congrArg _ (congrArg Units.val (e _ (LocallyAlgebraicSpan.place_mem_wild 𝔰 v)))
  suffices ∀ v ∈ lv 𝔫 S, ∀ᶠ a in 𝓝 1, ψ (rc 𝔫 S (part {v} a)) = algebraicIdeleCharacter 𝔰.X (fun σ => k (ArtinSoluble.L.side σ.2)) (part {v} a) by
    filter_upwards [rc_near 𝔫 fx, near_part (f := ψ.comp (rc 𝔫 S)) (g := (Units.coeHom _).comp (algebraicIdeleCharacter 𝔰.X fun σ => k (ArtinSoluble.L.side σ.2)).toMonoidHom) lev.1 this] with a e h
    rw [e, cg _ (b := part (lv 𝔫 S) a) fun v m => by simp [lev.2 m]]; exact h
  intro v m
  by_cases wd : v ∈ wild p _
  swap
  · filter_upwards [near_tame (rc 𝔫 S) wd] with a e
    rw [e, cg _ (b := 1) fun u m => by simp [ne_of_mem_of_not_mem m wd], map_one, map_one, Units.val_one]
  obtain ⟨v, rfl⟩ := (LocallyAlgebraicSpan.mem_wild_iff 𝔰).1 wd
  filter_upwards [((Continuous.units_map (𝔰.X.π v).toMonoidHom (𝔰.X.cont v)).tendsto' 1 1 (map_one _)).eventually (h F le v)] with a h
  rw [show part {𝔰.X.pl v} a = 𝔰.X.inc v (a.map (𝔰.X.π v).toMonoidHom) by
    rw [part_eq, 𝔰.X.inc_eq]; exact congrArg _ (Units.ext ((𝔰.X.iso v).eq_symm_apply.2 (LocallyAlgebraicSpan.π_eq 𝔰 v _).symm))]
  generalize a.map (𝔰.X.π v).toMonoidHom = u at h
  obtain ⟨P, w, i, l⟩ := ArtinSoluble.L.Op.CentralCharacterReciprocity.exists_symbol B (g := toAbsoluteGalois p v.emb) (𝔰.X.homeo v) (fun x => by rw [← π, 𝔰.X.π_eq]; rfl) u
  obtain ⟨x, hx, i⟩ : ∃ x : ((un 𝔫 P).adicCompletion 𝔫.fld)ˣ, ArtinSoluble.Z.PadicHeckeCharacter.recip 𝔫.fld P w = x ∧ 𝔰.X.inc v u = ArtinSoluble.L.Op.idele (un 𝔫 P) x := ⟨_, rfl, (𝔰.X.inc_eq ..).trans i⟩
  have pt : part {un 𝔫 P} (𝔰.X.inc v u) = 𝔰.X.inc v u := by rw [i, part_eq, evU_idele]
  by_cases c : un 𝔫 P = 𝔰.X.pl v
  · rw [LocallyAlgebraicSpan.algCharacter_inc, ← pt, (of_weil 𝔫 fx (c ▸ m) (hx.trans (by rw [i, evU_idele]))).2.2, e, 
      h (Fld.res le (weil 𝔫 w)) (by rw [show (Fld.res le (weil 𝔫 w)).1 = ofAbsGaloisRat p w.1 from rfl, ArtinSoluble.toAbsGaloisRat_ofAbsGaloisRat, l]), ArtinSoluble.L.Loc.algHom_apply]
    simp only [map_prod, map_zpow₀]; rfl
  · rw [← pt, ← part_inc, part_part, Set.singleton_inter_eq_empty.2 (by simpa), part_empty]; simp

end ArtinAllFields.EF.Op.EulerCycleRatio.RatioDeterminant
