import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Defs
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.RootPowers
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf WeightDiamondIwasawaAlgebra SrW Off IsCuspidalBaseChange₃ IsFamilyBaseChangeMap PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G G' G'' : Ground Δ c} {Bz : Z.Base B.p} {K K' : LimitField B.p}
  {X : Z.Family Bz K G.fam.HeckeRingScalarExtension} {X' : Z.Family Bz K' G'.fam.HeckeRingScalarExtension}
open Matrix
open scoped Classical

theorem ofRoots_inj {k : Type} [Field k] [Infinite k] {a b : Multiset k} (h : Z.ofRoots a = Z.ofRoots b) (n : a.card = b.card) : a = b := by
  have key : ∀ (a : Multiset k) (t : k), t ≠ 0 → (a.map fun x => Polynomial.X - C x).prod.eval t = t ^ a.card * (Z.ofRoots a).eval t⁻¹ := fun a t ht => by
    induction a using Multiset.induction with
    | empty => simp [Z.ofRoots]
    | cons x a ih => simp [Z.ofRoots_cons, ih]; field_simp; ring
  rw [← roots_multiset_prod_X_sub_C a, ← roots_multiset_prod_X_sub_C b]
  exact congrArg _ (eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : k)).infinite_compl.mono fun t ht =>
    (key a t ht).trans (by rw [key b t ht, h, n])))

theorem rev_pow {k n : Type} [Field k] [IsAlgClosed k] [Fintype n] [DecidableEq n] {M : Matrix n n k} {a} (h : Z.ofRoots a = M.charpolyRev)
    {f : ℕ} (hf : f ≠ 0) : (M ^ f).charpolyRev = Z.ofRoots (a.map (· ^ f)) := by
  have k : ∀ f : ℕ, (M ^ f).charpolyRev = Z.ofRoots (M.charpoly.roots.map (· ^ f)) := fun f => Polynomial.map_id.symm.trans (ArtinSoluble.Z.charpolyRev_pow (.id k) M f)
  exact (k f).trans (Z.ofRoots_pow_congr (by simpa [h] using (k 1).symm) hf)

theorem satAt {k : DworkFamily.St.Fld} [NumberField k] {n} {φ : RamanujanSelberg.G k n → ℂ} (cu : RamanujanSelberg.IsCuspForm φ) (sp : ArtinGalois.Aut.Sph φ) {w a} (h : RamanujanSelberg.Sat w φ a) :
    ArtinGalois.Fam.SatAt w φ a := ⟨φ, Submodule.subset_span ⟨sp, cu, .of_forall fun _ _ => id⟩, by cases cu; assumption, h⟩

theorem mem_sup {a b : DworkFamily.St.Fld} {g} : g ∈ Gal (a ⊔ b) ↔ g ∈ Gal a ∧ g ∈ Gal b :=
  SetLike.ext_iff.1 IntermediateField.fixingSubgroup_sup g

variable (Δ) in
def ind (s t : Fin B.p → GQ) (g : GQ) : Matrix (Fin B.p) (Fin B.p) (Qp B.p) :=
  .of fun a b => if (s a)⁻¹ * g * t b ∈ Gal Δ.d6.M then (Δ.d8.ψ ((s a)⁻¹ * g * t b)).val 0 0 else 0

section
variable (G) {g h : GQ} (hg : g ∈ Gal G.D.K)
include hg

theorem mem_M {k} (le : k ≤ G.D.K) : g ∈ Gal (k ⊔ G.A.M) ↔ g ∈ Gal Δ.d6.M := by
  rw [G.initialFamilyOf.2.2.2.1, mem_sup, mem_sup]
  exact ⟨(·.2.2), fun h => ⟨IntermediateField.fixingSubgroup_antitone le hg, IntermediateField.fixingSubgroup_antitone G.D.hFK hg, h⟩⟩

theorem mem_galois_sup_iff : g ∈ Gal (G.D.kF ⊔ G.A.M) ↔ g ∈ Gal Δ.d6.M := mem_M G hg (sup_le G.D.hEK G.D.hFK)

theorem t_mem (a b) : (G.A.t a)⁻¹ * g * G.A.t b ∈ Gal G.D.K := mul_mem (mul_mem (inv_mem (G.A.cos.1 a)) hg) (G.A.cos.1 b)

omit hg in
theorem t_inj {a b x} (h : (G.A.t a)⁻¹ * g * x ∈ Gal Δ.d6.M) (k : (G.A.t b)⁻¹ * g * x ∈ Gal Δ.d6.M) : a = b :=
  G.A.cos.2.1 a b ((mem_M G (mul_mem (inv_mem (G.A.cos.1 a)) (G.A.cos.1 b)) le_rfl).2 (by convert mul_mem h (inv_mem k) using 1; group))

theorem ind_mul (hh : h ∈ Gal G.D.K) {s u : Fin B.p → GQ} (hs : ∀ a, s a ∈ Gal G.D.K) (hu : ∀ a, u a ∈ Gal G.D.K) :
    ind Δ s G.A.t g * ind Δ G.A.t u h = ind Δ s u (g * h) := by
  ext a d
  obtain ⟨b, hb⟩ := G.A.cos.2.2 _ (mul_mem hh (hu d))
  rw [← mul_assoc] at hb
  have k := (mem_sup.1 hb).1
  rw [mem_M G k le_rfl] at hb
  rw [Matrix.mul_apply, Fintype.sum_eq_single b fun x n => mul_eq_zero_of_right _ (by exact if_neg fun m => n (t_inj G m hb))]
  simp only [ind, of_apply, show (s a)⁻¹ * (g * h) * u d = (s a)⁻¹ * g * G.A.t b * ((G.A.t b)⁻¹ * h * u d) by group,
    if_pos hb, mul_mem_cancel_right hb]
  split_ifs with m
  · rw [← G.initialFamilyOf.1, G.A.rep.1 _ ((mem_galois_sup_iff G (mul_mem (mul_mem (inv_mem (hs a)) hg) (G.A.cos.1 b))).2 m) _ ((mem_galois_sup_iff G k).2 hb)]
    simp [Matrix.mul_apply]
  · exact zero_mul _

variable {v : QPlace} (hv : ↑B.p ∉ v.ideal)
include hv

theorem ind_unr (hi : g ∈ v.I) : ind Δ G.A.t G.A.t g = 1 := by
  ext a b
  have k := t_mem G hg b b
  have i : (G.A.t b)⁻¹ * g * G.A.t b ∈ ((G.A.t b)⁻¹ • v).I := QPlace.mem_I_smul.2 (by simpa [mul_assoc] using hi)
  have m := (G.A.hMt _).1 (mem_sup.1 (G.A.unr ((G.A.t b)⁻¹ • v).ideal inferInstance ⟨i, IntermediateField.fixingSubgroup_antitone G.D.hFK k⟩)).2
  have m := (mem_M G k le_rfl).1 (mem_sup.2 ⟨k, (G.A.hM _).2 ⟨m.1, m.2.1⟩⟩)
  by_cases e : a = b
  · rw [e, ind, of_apply, if_pos m, ← G.initialFamilyOf.1, G.A.unrψ ((G.A.t b)⁻¹ • v).ideal inferInstance
      (by rwa [QPlace.natCast_mem_iff, QPlace.char_smul, ← QPlace.natCast_mem_iff]) _ ⟨i, (mem_galois_sup_iff G k).2 m⟩]
    simp
  · rw [one_apply_ne e]; exact if_neg fun x => e (t_inj G x m)

theorem pol_eq : G.A.Pol 1 g = (ind Δ G.A.t G.A.t g).charpolyRev := by
  have u : IsUnit (ind Δ G.A.t G.A.t g) := .of_mul_eq_one _ ((ind_mul G hg (inv_mem hg) G.A.cos.1 G.A.cos.1).trans
    (by rw [mul_inv_cancel, ind_unr G (one_mem _) hv (one_mem _)]))
  have e : G.A.psiEta 1 = Δ.d8.ψ := funext fun g => by rw [ArtinGalois.Fam.F0.psiEta, MonoidHom.one_apply, _root_.map_one, mul_one, G.initialFamilyOf.1]
  have key : ∀ A [Decidable (IsUnit A)], A = ind Δ G.A.t G.A.t g → (if h : IsUnit A then h.unit else 1).val = ind Δ G.A.t G.A.t g := by
    rintro _ _ rfl; rw [dif_pos u]; rfl
  exact congrArg charpolyRev (key _ (funext₂ fun a b => if_congr (mem_galois_sup_iff G (t_mem G hg a b)) (by rw [e]) rfl))
end

theorem seed_baseChange (hM : AuxiliaryFamilyStatements) (le : G.D.K ≤ G'.D.K) : IsCuspidalBaseChange₃ G.φ0 G'.φ0 := by
  have key := fun G : Ground Δ c => (hM.seed B G.D G.A 1 G.φ0 G.seed.1 G.seed.2.1 .one G.seed.2.2.2).2.1
  obtain ⟨cu, ⟨sp, -⟩, -⟩ := G.seed.2.2.2
  obtain ⟨cu', ⟨sp', -⟩, -⟩ := G'.seed.2.2.2
  refine ⟨cu, cu', sp, sp', ?_⟩
  filter_upwards [sp', (Ideal.finite_factors (I := Ideal.span {(B.p : 𝓞 G'.D.K)}) (by simp [B.fp.out.ne_zero])).compl_mem_cofinite]
    with w' ⟨a', ha'⟩ hv w f a deg ha
  obtain ⟨v, rfl⟩ := place_surjective₃ w'
  obtain rfl := (place_lies_over_iff le).1 deg.1
  have hv : ↑B.p ∉ v.ideal := fun k => hv (Ideal.dvd_span_singleton.2 (natCast_mem_place_iff.2 k))
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, DworkFamily.St.IsFrob G.D.K v.ideal Φ := FrobeniusInertiaGalois₂.exists_frob G.D.K v.ideal
  obtain ⟨Φ', hΦ'⟩ : ∃ Φ, DworkFamily.St.IsFrob G'.D.K v.ideal Φ := FrobeniusInertiaGalois₂.exists_frob G'.D.K v.ideal
  have hp : ∀ a, ArtinGalois.Fam.hp B a = Z.ofRoots (a.map B.iC.symm) := fun a => by simp [ArtinGalois.Fam.hp, Z.ofRoots]
  have e := key G _ _ Φ a (mt natCast_mem_place_iff.1 hv) ⟨inferInstance, rfl⟩ hΦ (satAt cu sp ha)
  have e' := key G' _ _ Φ' a' (mt natCast_mem_place_iff.1 hv) ⟨inferInstance, rfl⟩ hΦ' (satAt cu' sp' ha')
  have sub : Gal G'.D.K ≤ Gal G.D.K := IntermediateField.fixingSubgroup_antitone le
  have m := inv_mem hΦ.1
  have m' := sub (inv_mem hΦ'.1)
  have t := G.A.cos.1
  have t' := fun a => sub (G'.A.cos.1 a)
  have i : Φ ^ f * Φ'⁻¹ ∈ v.I := frob_div (frob_pow hΦ.2 f) (by rw [qN_eq_absNorm_pl, ← deg.2]; exact hΦ'.2)
  have mi := mul_mem (pow_mem hΦ.1 f) m'
  have pow : ∀ n : ℕ, ind Δ G.A.t G.A.t Φ⁻¹ ^ n = ind Δ G.A.t G.A.t (Φ⁻¹ ^ n * (Φ ^ f * Φ'⁻¹)) := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_mul, ind_unr G mi hv i]
    | succ n ih => rw [pow_succ', ih, ind_mul G m (mul_mem (pow_mem m n) mi) t t, pow_succ', mul_assoc]
  have inv : ind Δ G.A.t G'.A.t 1 * ind Δ G'.A.t G.A.t 1 = 1 :=
    mul_eq_one_comm.1 (by rw [ind_mul G (one_mem _) (one_mem _) t' t', mul_one, ind_unr G' (one_mem _) hv (one_mem _)])
  have cj : ind Δ G'.A.t G'.A.t Φ'⁻¹ = ind Δ G'.A.t G.A.t 1 * ind Δ G.A.t G.A.t Φ⁻¹ ^ f * ind Δ G.A.t G'.A.t 1 := by
    rw [pow, inv_pow, inv_mul_cancel_left, ind_mul G (one_mem _) m' t' t, one_mul, ind_mul G m' (one_mem _) t' t', mul_one]
  rw [hp, pol_eq G m hv] at e
  rw [hp, pol_eq G' (inv_mem hΦ'.1) hv, cj, ← reverse_charpoly, charpoly_mul_comm, ← mul_assoc, inv, one_mul, reverse_charpoly, rev_pow e (deg_ne deg)] at e'
  suffices a' = a.map (· ^ f) from this ▸ ha'
  exact Multiset.map_injective B.iC.symm.injective (by simpa using ofRoots_inj e' (by simp [ha.1, ha'.1]))

end ArtinSoluble.Main.LayerFamilies
