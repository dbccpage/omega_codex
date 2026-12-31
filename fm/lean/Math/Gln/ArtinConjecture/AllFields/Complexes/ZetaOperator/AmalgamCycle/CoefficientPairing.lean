import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamCycle.SlantProduct
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamChangeOfRings
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.DistributionCochains
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DerivedInvariantsMain
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Zeta
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.AmalgamCycle
open Ch ArtinAllFields.Cx AmalgamFibre Shuffle
open ArtinSoluble.Z.K (map_cob cob_map cob_smul cob_congr cob_mem cob_sub cob_cob cob_cons)
attribute [-simp] Subgroup.coe_subtype
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {H : Hyp n R X S} {χ : (Af K)ˣ →* Rˣ} {a : GA K n × GA K 1} {T : Set (Fin (n + 1))} {f : GA K n → H.W} {τ : Chr q K}

variable (H f) in
def pg : (cover X S χ a T).Ch →ₗ[R] (H.mir χ a T).Ch := Sys.map _ _ id fun φ z => φ z.2 • f z.1

theorem isMap_pairing (m : f ∈ H.atLat a) : (cover X S χ a T).IsMap (H.mir χ a T) Subtype.val id fun φ z => φ z.2 • f z.1 := ParabolicAmalgam.isMap_tmul m

theorem linOn_atLat_pg (x : (cover X S χ a T).Ch) : LinOn (H.atLat a) (pg H · x) := ParabolicAmalgam.tmul_lin x

theorem pg_eq_zero_of_mem_null (m : f ∈ H.atLat a) {s} {x : (cover X S χ a T).Ch} (c : x ∈ car χ T _ s) (z : f ∈ H.low.null s) : pg H f x = 0 := ParabolicAmalgam.tmul_null m z c

theorem pg_deck_invariant (lev : IsLev p S) (m : f ∈ H.atLat a) (g : grp X S a) (x : (cover X S χ a T).Ch) :
    pg H (H.low.ρ g.1.m.1 f) (Sys.deck _ _ g x) = pg H f x := by
  first | exact ParabolicAmalgam.tmul_deck lev.wild m g x | exact ParabolicAmalgam.tmul_deck m g x

theorem val_vec (lev : IsLev p S) (κ : X.KroneckerData R) {s φ} (m : φ ∈ (cover X S χ a T).sub s) (w : H.W) : val S a κ s (φ · • w) = (val S a κ s φ : R) • w := by
  rw [ParabolicAmalgam.val_eq, ParabolicAmalgam.val_eq]; exact (ParabolicAmalgam.isDistributionCocycle_kc κ).uni_smul (χ := χ) m w

theorem neZero (hτ : IsRetr p S τ) : NeZero q := by obtain ⟨e, rfl⟩ := hτ.pow; infer_instance

theorem ext_admissible (h : H.Ok 1) (hτ : IsRetr p S τ) : (H.ext q).Ok (univ R τ) := have := neZero hτ; BocksteinCap.admissible_ext_univ h hτ.smooth

theorem isChange_up : IsChange (H.upW q) H.low (H.ext q).low := 
  ⟨rfl, fun _ _ => rfl, fun _ _ m => BocksteinCap.coef_comp _ m fun _ => BocksteinCap.up_mem, fun _ _ => BocksteinCap.vanish_comp _⟩

theorem isChange_red : IsChange (Cyc.aug R q).toRingHom.toSemilinearMap (uni X S (univ R τ) a T) (uni X S 1 a T) := 
  have k := BocksteinCap.isChange_cover (X := X) (S := S) (R := R) (τ := τ) (a := a) (T := T)
  ⟨rfl, fun g φ => funext fun _ => (map_mul (Cyc.aug R q) _ _).trans (congrArg (· * _) (BocksteinCap.aug_wt _)), k.sub, k.null⟩

theorem reduction_pairing (h : H.Ok 1) (hτ : IsRetr p S τ) (m : f ∈ H.atLat a) (B x) :
    H.red τ B ((H.ext q).mirrorChainMap _ a T _ (pg (H.ext q) (H.upW q ∘ f) x)) = H.mirrorChainMap 1 a T _ (pg H f (red R X S a T τ x)) := by
  have := neZero hτ
  rw [BocksteinCap.red_mirrorChainMap h hτ.smooth, pg, BocksteinCap.change_pair (BocksteinCap.atLat_up m)]; simp only [Function.comp_apply, BocksteinCap.down_up, pg]

theorem inc_mirrorChainMap (h : H.Ok χ) (B x) : inc _ (H.high χ B) (H.mirrorChainMap χ a T (H.high χ .univ) x) = H.mirrorChainMap χ a T _ x := by
  have i : (H.high χ .univ).IsMap (H.high χ B) id id id := ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => id, fun s _ f _ z => by
    rw [List.map_id]
    exact fun y m => z y fun F k => (m F k).imp_right (.imp_right (.imp_right fun u T v => (u T v).imp_right (Set.image_mono B.subset_univ ·)))⟩
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of s F m =>
    rw [Hyp.mirrorChainMap, Hyp.mirrorChainMap, (isHom_mirrorChainMap h a T _).1.desc_of m, (isHom_mirrorChainMap h a T _).1.desc_of m]
    cases s; exact map_zero _
    simp only [highCo, i.map_of (BocksteinCap.chart_sub h m _), List.map_id, id]

theorem zeta_smul (κ : X.KroneckerData R) (h : H.Ok χ) {la : (Af K)ˣ → R} (cl : IsClassFn S la) (c : R) :
    X.zeta S (kernel κ n n) (fun x => c * la x) H.low = c • X.zeta S (kernel κ n n) la H.low := by
  have : NeZero n := ⟨h.pos⟩
  have z := Side.isStdZ h.lev h.nil (isKernel κ n n) cl
  simpa only [sub_smul, one_smul, sub_add_cancel] using! (z.linear z (.sys H.π (X.allow S H.𝓘) (X.isSupp_allow h.lev)) (c - 1)).1

theorem exists_up (κ : X.KroneckerData R) : ∃ κ' : X.KroneckerData (Cyc R q), IsUp κ κ' := by
  have := Kron.exists_map κ (algebraMap R (Cyc R q))
  rwa [show (algebraMap R (Cyc R q)).toMonoidHom.comp ((Units.coeHom R).comp ((eps p X.P R).comp princ)) = (Units.coeHom _).comp ((eps p X.P _).comp princ) from
    MonoidHom.ext fun _ => (BocksteinCap.eps_up _ _).symm] at this

end ArtinAllFields.Zeta.AmalgamCycle
