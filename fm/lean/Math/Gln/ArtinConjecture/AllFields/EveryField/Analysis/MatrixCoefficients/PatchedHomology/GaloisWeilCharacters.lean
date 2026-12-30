import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.OperatorDefs
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.Find
open ArtinSoluble ArtinSoluble.L
open Pat (OO ultraLimitHom)
variable {p n : ℕ} [Fact p.Prime] {Λ A : Type} [CommRing Λ] [Algebra ℤ_[p] Λ] [CommRing A]

theorem isFrobQ_dec (B : Base p) (g) {s} (h : HasDeg s 1) : (B.place g).IsFrobQ (B.dec g s) := by
  obtain ⟨γ, e, j⟩ := B.dec₀_spec s
  refine ⟨g⁻¹, fun _ => B.v₀, fun _ => γ, rfl, fun _ x => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := MulAction.surjective γ x
    have le : ‖B.j x‖ ≤ 1 := (Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl p))).mem_of_integral (map_isIntegral_int B.j x.2).tower_top
    have := h _ le
    rw [pow_one, ← j, norm_sub_rev, ← map_pow, ← map_sub] at this
    rw [inv_smul_smul, B.mem_v₀, B.v₀_eq, B.toZ.char_inducedPlace]; exact this
  · rw [B.dec_apply, e, inv_inv]; exact (inv_mul_cancel (g⁻¹ * ofAbsGaloisRat p γ * g)).symm ▸ one_mem _

section
variable {E : ImagQuad p} {F : Fld E} {S : F.Lev} (δ : S.H →* Λˣ) (s : Bool) (k : ℤ) (f : Λ →+* A) {w w' : Place p}

def unr (w : Place p) (γ : 𝔾 p) : Λˣ := δ (S.loc w γ) ^ cond s (1 : ℤ) (-1) * Units.map (algebraMap ℤ_[p] Λ).toMonoidHom (eps p γ ^ (-k))

def IsUnr (w : Place p) : Prop := ∀ γ ∈ F.G, γ ∈ w.I → f (unr δ s k w γ) = 1

def root (v : F.Prime) : Aˣ := (unr δ s k v.place (Gal.frob v)).map f.toMonoidHom

variable {δ s k f}

theorem unr_smul {g} (m : g ∈ F.G) (γ) : unr δ s k (g • w) (g * γ * g⁻¹) = unr δ s k w γ := by
  rw [unr, S.loc_smul m, map_mul (eps p), map_mul (eps p), map_inv (eps p), mul_inv_cancel_comm, unr]

theorem unr_mul {a b} (ha : a ∈ w.D ⊓ F.G) (hb : b ∈ w.D ⊓ F.G) : unr δ s k w (a * b) = unr δ s k w a * unr δ s k w b := by
  rw [unr, S.loc_mul ha hb, map_mul (eps p), δ.map_mul, mul_zpow, mul_zpow, MonoidHom.map_mul]; exact mul_mul_mul_comm ..

theorem IsUnr.move (h : IsUnr δ s k f w) (e : F.prime w = F.prime w') : IsUnr δ s k f w' := fun γ a b => by
  obtain ⟨g, m, rfl⟩ := F.prime_eq_iff.1 e
  rw [← unr_smul m]; exact h _ ((Place.Aux.conj_iff m _).2 a) (Place.conj_mem_I_smul.2 b)

theorem IsUnr.frob (h : IsUnr δ s k f w) {γ} (fr : w.IsFrob F.G γ) : f (unr δ s k w γ) = root δ s k f (F.prime w) := by
  replace h := h.move (F.prime_place _).symm
  replace fr := fr.smul (F.mover_mem w)
  rw [← unr_smul (F.mover_mem w)]
  rw [F.mover_smul] at fr ⊢
  generalize F.mover w * γ * (F.mover w)⁻¹ = γ at fr
  generalize F.prime w = v at *
  have f₀ : v.place.IsFrob F.G (Gal.frob v) := Classical.epsilon_spec (p := fun g : F.G => v.place.IsFrob F.G g) ⟨⟨γ, fr.1⟩, fr⟩
  have m := f₀.isFrob_iff.1 fr
  rw [← mul_inv_cancel_left (Gal.frob v).1 γ, unr_mul ⟨f₀.mem_D, f₀.1⟩ ⟨Place.I_le_D _ m.1, m.2⟩, Units.val_mul, f.map_mul, h _ m.2 m.1, mul_one]; rfl

theorem dec_mem (B : Base p) (g) (t : (B.fld F.K g).fixingSubgroup) : B.dec g t ∈ (B.place g).D ⊓ F.G := ⟨B.mem_D.2 ⟨_, rfl⟩, (B.loc F.K g t).2⟩

open Blk in
theorem IsUnr.weil {B : Base p} {g} (h : IsUnr δ s k f (B.place g)) {Φ w : Blk.weil (B.fld F.K g)} {e : ℕ}
    (hΦ : Blk.deg Φ.1 = (F.prime (B.place g)).place.resDeg F.G) (hw : Blk.deg w.1 = Blk.deg Φ.1 * e) :
    f (unr δ s k (B.place g) (B.dec g (weilToGalois w))) = root δ s k f (F.prime (B.place g)) ^ e := by
  have mem := dec_mem (F := F) B g
  generalize B.fld F.K g = K at *
  have ine {a b : Weil p} {e : ℕ} (d : Blk.deg b = Blk.deg a * e) : B.dec g (gal ((a ^ e)⁻¹ * b)) ∈ (B.place g).I :=
    B.dec_mem_I.2 ((exists_weil_iff _ _).1 ⟨_, rfl, by unfold Blk.deg at d ⊢; rw [map_mul, map_inv, map_pow, toAdd_mul, d]; simp [mul_comm]⟩)
  let c : Blk.weil K →* Λˣ := .mk' (fun w => unr δ s k (B.place g) (B.dec g (weilToGalois w))) fun a b => by rw [← unr_mul (mem _) (mem _), ← map_mul (B.dec g)]; rfl
  obtain ⟨φ, one⟩ := deg_surjective (p := p) 1
  rw [← F.mover_smul, Place.Aux.resDeg_conj (Place.Aux.conj_iff (F.mover_mem _))] at hΦ
  have i := ine (a := φ) (b := Φ.1) (e := (B.place g).resDeg F.G) (by rw [one, one_mul, hΦ])
  simp only [map_mul, map_inv, map_pow] at i
  rw [← h.frob ⟨(mem (weilToGalois Φ)).2, _, isFrobQ_dec B g ((exists_weil_iff _ 1).1 ⟨φ, rfl, one⟩), i⟩]
  show f (c w) = f (c Φ) ^ e
  rw [← mul_inv_cancel_left (Φ ^ e) w, c.map_mul, Units.val_mul, f.map_mul, show f (c ((Φ ^ e)⁻¹ * w)) = 1 from h _ (mem _).2 (ine hw), mul_one, c.map_pow]
  exact f.map_pow _ _
end

variable {D : Setting p} {S : D.K.Lev} {W : Type} [CommRing W] [EF.IsScal p W] [Algebra ℤ_[p] W] (𝔣 : RankInduction₂.Frame W n S) (g : RankInduction₂.𝕋 (OO W) D.K n →+* A) (v : D.B.PrimesAboveP D.K.K)

theorem up_eq : Gal.up (D.K.prime (D.B.place v.emb)) = inP v := by
  rw [Gal.up, inP, decide_eq_decide, ← D.K.mover_smul, ← inv_inv (D.K.mover _), ← D.B.place_mul, D.place_mem_P, D.place_mem_P]
  exact mul_mem_cancel_right (inv_mem (D.K.le (D.K.mover_mem _)))

def pt : 𝔣.Λ →+* A := (g.comp 𝔣.x).comp (algebraMap _ _)

theorem pt_apply (z) : pt 𝔣 g z = g (𝔣.ι (ultraLimitHom _ fun _ => z)) := congrArg (g.comp 𝔣.ι) (Sh.lim_red 𝔣.Λ fun _ => z)

theorem pt_scalar (a : W) : pt 𝔣 g (algebraMap W _ a) = scalars g a := (pt_apply ..).trans (congrArg g (𝔣.scalar fun _ => a))

theorem chars_eq (dual i k t) : chars 𝔣 g v dual i t = ((Units.map (pt 𝔣 g).toMonoidHom (Units.map (algebraMap ℤ_[p] 𝔣.Λ).toMonoidHom (MC.fixingCyclotomicCharacter t)) ^ k *
    Units.map (pt 𝔣 g).toMonoidHom (unr (𝔣.y.δ (cond (inP v == dual) i.rev i)) (inP v) k (D.B.place v.emb) (D.B.dec v.emb t))) ^ cond (inP v == dual) (-1 : ℤ) 1 : Aˣ) := by
  obtain ⟨c, hc⟩ : ∃ c : v.K.fixingSubgroup →* S.H, ∀ t : v.K.fixingSubgroup, S.loc (D.B.place v.emb) (D.B.dec v.emb t) = c t :=
    ⟨.mk' (fun t => S.loc (D.B.place v.emb) (D.B.dec v.emb t)) fun a b => by rw [← S.loc_mul (dec_mem _ _ a) (dec_mem _ _ b), ← map_mul (D.B.dec _)]; rfl, fun _ => rfl⟩
  rw [chars, ← pt_apply, unr, hc, hc, show eps p (D.B.dec v.emb t) = MC.fixingCyclotomicCharacter t from D.B.eps_dec]
  refine congrArg Units.val (?_ : Units.map (pt 𝔣 g).toMonoidHom _ = _)
  generalize Units.map (pt 𝔣 g).toMonoidHom = f
  generalize Units.map (algebraMap ℤ_[p] 𝔣.Λ).toMonoidHom = a
  cases dual <;> cases inP v <;> simp

variable {𝔣 g v} in
theorem isUnr_of_hasWts {dual h} (wt : HasCrystallineWeights 𝔣 g v dual h) (i) :
    IsUnr (𝔣.y.δ i) (inP v) (cond (inP v == dual) (-h i.rev) (h i)) (pt 𝔣 g) (D.B.place v.emb) := fun γ a b => by
  obtain ⟨t, rfl⟩ := D.B.mem_D.1 (Place.I_le_D _ b)
  obtain ⟨t, rfl⟩ : ∃ t' : v.K.fixingSubgroup, t'.1 = t := ⟨⟨t, by rw [Base.PrimesAboveP.K, D.B.fixingSubgroup_fld]; exact a⟩, rfl⟩
  have e := wt.eq (cond (inP v == dual) i.rev i) t (D.B.dec_mem_I.1 b)
  rw [chars_eq (k := cond (inP v == dual) (-h i.rev) (h i)), ← pt_scalar 𝔣, ← IsScalarTower.algebraMap_apply] at e
  replace e : _ = Units.map (pt 𝔣 g).toMonoidHom (Units.map (algebraMap ℤ_[p] 𝔣.Λ).toMonoidHom (MC.fixingCyclotomicCharacter t ^ h (cond (inP v == dual) i.rev i))) := Units.ext e
  refine congrArg Units.val (?_ : Units.map (pt 𝔣 g).toMonoidHom _ = 1)
  generalize Units.map (pt 𝔣 g).toMonoidHom = f at e ⊢
  generalize (inP v == dual) = o at e ⊢
  cases o <;> simpa using e

end ArtinAllFields.EF.An.Find
