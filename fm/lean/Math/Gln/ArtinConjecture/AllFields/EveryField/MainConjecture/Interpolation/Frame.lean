import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.Patching
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Dictionary
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FramePolydisc
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.DiagonalBlocks
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.NoetherianDescent
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Interpolation₂
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open scoped RankInduction₂.Fr
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W R O O' : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W]
  [CommRing R] [IsCNL R] [CommRing O] [IsCNL O] [CommRing O'] [IsCNL O'] {S T : F.Lev} {Q : ℕ → F.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num F} {θ : 𝔣.Ops 𝔫 → R}
  {𝔷 : OperatorMeasure 𝔫}
open Sh (TruncatedStageRing StageRingProduct)

theorem not_wild {v} (h : v ∉ S.primes) : ¬ Wild v := fun w => h (w.mem S)

theorem coeff_eig {k : Type} [CommRing k] (g : 𝕋 (OO W) F n →+* k) {v} (h : ¬ Wild v) (i) : ((eig 𝔣 g).hecke v).coeff i = g ((uT _ F n).rev ⟨v, h⟩ i) :=
  (congrArg (Polynomial.coeff · i) (dif_neg h)).trans (Polynomial.coeff_map ..)

theorem rev_eq {d : Dat F n O} {v} {M : Gal.Mat n O} (h : d.a v = fun i => (M - 1).charpoly.coeff i.1) (i) : d.rev v i = M.charpolyRev.coeff i := by
  rw [Dat.rev, Dat.Q, h, (Summands₂.mon_charpoly _).eq_poly, ← (Matrix.scalar (Fin (n + 1)) (α := O)).map_one, Matrix.charpoly_sub_scalar, Polynomial.comp_assoc,
    ← Matrix.reverse_charpoly]
  simp [Polynomial.reverse]

theorem constant_frame_datum_valid (dp : S.IsDeep) : 𝔣.y.st.Ok := 𝔣.small.ok dp fun u => PComplete.mem_maximalIdeal p W (by simpa using u.map MvPowerSeries.constantCoeff)

theorem wild_ext {δ δ' : S.H →* Oˣ} (h : ∀ (v : WildPrime F) (g : Gal.Dec v.1), δ (S.loc v.1.place g.1) = δ' (S.loc v.1.place g.1)) (a) : δ (𝔫.toH S a) = δ' (𝔫.toH S a) := by
  rw [Sh.FixedFieldPlaces.wildPartLimit_apply, 𝔫.lim_part S fun _ => ArtinAllFields.Cx.wild p 𝔫.K, Fld.Lev.part, Fld.Lev.lift_eq_prod, map_prod δ, map_prod δ']
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs with w
  · generalize S.proj v _ = b
    obtain ⟨b, rfl⟩ := ArtinSoluble.toCl_surjective _ _ b
    have := h ⟨v, (Eventually.exists w).elim fun m => (𝔫.stagePlace_wild _ m).1.1⟩ ⟨⟨b, b.2.2⟩, b.2.1⟩
    simpa only [Fld.Lev.loc_place, cl_coe] using this
  · exact δ.map_one.trans δ'.map_one.symm

variable [Algebra ℤ_[p] O] [Algebra (Witt p) O]

variable (𝔫) in
abbrev frameIdeleChar (δ : T.H →* Oˣ) (j : ℕ) := (Units.map (algebraMap O (TruncatedStageRing O j)).toMonoidHom).comp (δ.comp ((𝔫.lim T).comp (Pi.constMonoidHom ℕ _)))

theorem stage_of_eig {δ : Fin (n + 1) → T.H →* Oˣ} {x Θ} (h : 𝔷.IsEig δ x Θ) {c : ThetaCoefficientIndex F} (md : MC.Mod (𝔷.X ⊔ T) c.S) :
    ∃ d ∈ Set.Icc (-(F.d * (n + 1) ^ 2) : ℤ) (F.d * (n + 1) ^ 2), ∀ j L χ, 𝔫.lev T 0 = L → (fun i => frameIdeleChar 𝔫 (δ i) j) = χ →
      Stage 𝔫 {v | v.place.IsFixed} L χ d (𝔷.op _ n L c) (fun v k => algebraMap O _ ((x (frob v)).charpolyRev.coeff k)) (algebraMap O _ (c.of Θ)) := by
  obtain ⟨d, hd, h⟩ := h
  refine ⟨d, abs_le.1 hd, ?_⟩
  rintro j _ _ rfl rfl
  obtain ⟨z, h⟩ := h j
  refine ⟨fun T => z.val (T.on _ _), ⟨z.v, z.ℓ, z.cyc, z.cocyc, fun _ => rfl⟩, fun w hw b => ?_⟩
  obtain ⟨w, rfl⟩ := (Set.range_list_map fun a : {v : F.Prime // v.place.IsFixed ∧ v ∉ T.primes} × ℕ => (a.1.1, a.2)).superset
    fun a (m : a ∈ w) => ⟨(⟨a.1, (hw a m).1, fun k => (hw a m).2 ⟨_, k, rfl⟩⟩, a.2), rfl⟩
  replace h := h w (cond b (some c) none) (by cases b <;> simp [md])
  rw [RingHom.map_mul, map_list_prod, List.map_map] at h
  rw [List.map_map, List.map_map]
  cases b <;> exact h

variable (𝔷 n) in
def Pushes : Prop := ∀ (A A' : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] [CommRing A'] [Algebra ℤ_[p] A'] [Algebra (Witt p) A'] (φ : A →+* A'),
  Sh.IsSt p A → Sh.IsSt p A' → φ.comp (algebraMap (Witt p) A) = algebraMap _ _ → ∀ L (c : ThetaCoefficientIndex F), MC.Mod 𝔷.X c.S → ArtinAllFields.Cx.IsLev p L → L ⊆ 𝔫.lev c.S 0 →
  ((𝔷.op A n L c).push φ _ - 𝔷.op A' n L c).Null

variable (S Q 𝔷) in
structure IsClassical (d : Dat F n O) (x : MatRep F.G (Fin (n + 1)) O) (δ : Fin (n + 1) → S.H →* Oˣ) (x' : ℕ → MatRep F.G (Fin (n + 1)) O)
    (δ' : ∀ m, Fin (n + 1) → (Q m).H →* Oˣ) (θ' : ℕ → Sys F O) : Prop where
  st : Stages S Q
  mem : ∀ a, d.co a ∈ maximalIdeal O
  a : ∀ v, d.a v = fun i => (x (frob v.1) - 1).charpoly.coeff i.1
  small : ∀ i a, (δ i a).1 - 1 ∈ maximalIdeal O
  wild : ∀ (v : WildPrime F) (g : Gal.Dec v.1) i, δ i (S.loc v.1.place g.1) = d.δ v g i
  inj : ∀ v : Sh.Tame S, Function.Injective fun i => (δ i v.φ).1
  roots : ∀ v : Sh.Tame S, (x (frob v.1.1)).charpoly = ∏ i, (.X - .C (δ i v.φ).1)
  τ : ∀ (v : Sh.Tame S) i, δ i v.τ = 1 + (poly (d.η ⟨v.1.1, v.2⟩)).eval ((δ i v.φ).1 - 1)
  chr : ∀ j, ∀ᶠ m in NatHyperfilter, ∀ i, frameIdeleChar 𝔫 (δ' m i) j = 𝔫.chr ((Units.map (algebraMap O (TruncatedStageRing O j)).toMonoidHom).comp (δ i)) m
  hecke : ∀ v : F.Prime, v.place.IsFixed → ∀ k, (UltraRing.mk fun m => (x' m (frob v)).charpolyRev.coeff k) = algebraMap O _ ((x (frob v)).charpolyRev.coeff k)
  eig : ∀ᶠ m in NatHyperfilter, 𝔷.IsEig (δ' m) (x' m) (θ' m)

theorem esym_eq {M : Gal.Mat n O} {α : Fin (n + 1) → O} (h : M.charpoly = ∏ i, (.X - .C (α i))) (i : Fin (n + 1)) :
    (-1) ^ (i.1 + 1) * M.charpolyRev.coeff (i + 1) = Sh.esym α i := by
  have := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map α) (k := n + 1 - (i + 1)) (by simp; omega)
  rw [Multiset.map_map, Multiset.card_map, Finset.card_val, Finset.card_fin, Nat.sub_sub_self (show i.1 + 1 ≤ _ from i.2), Finset.esymm_map_val] at this
  rw [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Polynomial.revAt_le i.2, h]
  exact (congrArg _ this).trans (by rw [← mul_assoc, ← mul_pow]; simp [Sh.esym])

variable (f : W →+* O) [IsLocalHom f] (u : OO O →+* O') [IsLocalHom u] {g : 𝕋 (OO W) F n →+* O'} {d : Dat F n O}
  (gC : ∀ c, g (algebraMap _ _ (ultraLimitHom W c)) = u (ultraLimitHom O (f ∘ c))) (gX : ∀ a, g (Ser.X _ a) = u (Fr.const O (d.co a)))
include gC gX

variable (𝔣) in
theorem exists_psi (m : ∀ a, d.co a ∈ maximalIdeal O) :
    ∃ ψ : 𝔣.Λ →+* O, IsLocalHom ψ ∧ (∀ w, ψ (.C w) = f w) ∧ ∀ a, g (𝔣.ι (ultraLimitHom _ a)) = u (ultraLimitHom O (ψ ∘ a)) := by
  obtain ⟨ψ, l, hC, hX⟩ : ∃ ψ : 𝔣.Λ →+* O, IsLocalHom ψ ∧ (∀ w, ψ (.C w) = f w) ∧ ∀ k, ψ (.X k) = d.co (𝔣.var k) := by
    let := f.toAlgebra
    obtain ⟨ψ, a, b⟩ := ArtinSoluble.R.Main.exists_eval (Λ := W) (maximalIdeal O) _ fun k => m (𝔣.var k)
    exact ⟨ψ, ⟨fun s h => MvPowerSeries.isUnit_iff_constantCoeff.2 (by_contra fun n => (Submodule.sub_mem_iff_left _ (map_nonunit f _ n)).1 (b s) h)⟩, ψ.commutes, a⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : OO 𝔣.Λ →+* O', ∀ c, Ψ (ultraLimitHom _ c) = u (ultraLimitHom O (ψ ∘ c)) := ⟨u.comp (UltraRing.map (UltraRing.map ψ)), fun _ => rfl⟩
  obtain ⟨ρ, _, hρ⟩ : ∃ ρ : OO W →+* OO O, IsLocalHom ρ ∧ ∀ c, ρ (ultraLimitHom W c) = ultraLimitHom _ (f ∘ c) :=
    ⟨UltraRing.map (UltraRing.map f), inferInstanceAs (IsLocalHom (UltraRing.map (UltraRing.map f))), fun _ => rfl⟩
  let := (u.comp ρ).toAlgebra
  have : IsLocalHom (algebraMap (OO W) O') := RingHom.isLocalHom_comp u ρ
  obtain ⟨e, eC, eX⟩ := Fr.exists_ser (W := W) (σ := Fin 𝔣.r)
  have su : Function.Surjective (ultraLimitHom W) := (UltraRing.mk_surjective.comp (UltraRing.mk_surjective (A := W)).comp_left).forall.2 fun a => ⟨fun i => a i.1 i.2, rfl⟩
  have k (G : OO 𝔣.Λ →+* O') (a : ∀ c, G (ultraLimitHom _ (MvPowerSeries.C ∘ c)) = u (ultraLimitHom O (f ∘ c))) (b : ∀ k, G (Fr.const _ (.X k)) = u (Fr.const O (d.co (𝔣.var k)))) :
      ∃ H : Ser (OO W) (Fin 𝔣.r) →ₐ[OO W] O', IsLocalHom H ∧ (∀ k, H (Ser.X _ k) = u (Fr.const O (d.co (𝔣.var k)))) ∧ ∀ a, H (e a) = G a := by
    let H : _ →ₐ[OO W] O' := ⟨G.comp e.symm.toRingHom, su.forall.2 fun c => show G (e.symm _) = u (ρ _) by rw [← eC, e.symm_apply_apply, a, hρ]⟩
    have h (a) : H (e a) = G a := congrArg G (e.symm_apply_apply a)
    simp only [← h, eX] at b
    exact ⟨H, (Ser.isLocalHom_iff H).2 fun k => b k ▸ map_nonunit u _ (map_nonunit _ _ (m _)), b, h⟩
  obtain ⟨H, _, a, b⟩ := k (g.comp 𝔣.ι) (fun c => (congrArg g (𝔣.scalar c)).trans (gC c)) fun k => (congrArg g (𝔣.ι_X k)).trans (gX _)
  obtain ⟨H', _, a', b'⟩ := k Ψ (fun c => by simp only [hΨ, Function.comp_def, hC]) fun k => by rw [← hX]; exact hΨ fun _ => .X k
  obtain rfl := Ser.hom_ext H H' fun k => by rw [a, a']
  exact ⟨ψ, l, hC, fun c => (b _).symm.trans ((b' _).trans (hΨ c))⟩

end ArtinAllFields.EF.MC.Interpolation₂
