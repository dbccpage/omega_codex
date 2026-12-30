import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Bounded
noncomputable section
open scoped ArtinAllFields.Cx.Lc ArtinAllFields.Cx.Tr Classical Pointwise
namespace ArtinAllFieldsProofs.NeatLevelResolution.CoefficientLatticeDecomposition
open CategoryTheory Function Topology ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh
variable {p N : ℕ} [Fact p.Prime] {K R H W : Type} [Group H] [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W]
  (X : Side p K) {S : Set (Pl K)} {A : Set (Pos K)} {𝔅 : Set (GA K N × H × R)} {V V' : Rep.{0} R H} {U : Subgroup (GA K N)}

theorem cut_mem (un : ∀ b ∈ 𝔅, IsUnit b.2.2) {f g} (m : f ∈ coef S U (indSub 𝔅 V)) (m' : g ∈ coef S U (indSub 𝔅 V')) :
    (fun a => if g a = 0 then 0 else f a) ∈ coef S U (indSub 𝔅 V) := by
  have one {f g} (m : f ∈ indSub 𝔅 V) (m' : g ∈ indSub 𝔅 V') : (fun a => if g a = 0 then 0 else f a) ∈ indSub 𝔅 V := by
    obtain ⟨a, c, C, k, e⟩ := m
    refine ⟨fun b h x => ?_, (c.and m'.2.1).mono fun _ h _ => by simp [h.1, h.2], C, k, fun x h => by simp [e x h]⟩
    have : g (x * b.1) = 0 ↔ g x = 0 := by rw [← m'.1 b h x, (un b h).smul_eq_zero, map_eq_zero_iff _ (V'.ρ.apply_bijective _).1]
    by_cases z : g x = 0 <;> simp [this, z, a b h]
  obtain ⟨a, b, c, C, k, e⟩ := m
  exact ⟨fun x => one (a x) (m'.1 x), fun u h _ => by simp [b u h, m'.2.1 u h], (c.and m'.2.2.1).mono fun _ h _ => by simp [h.1, h.2], C, k, fun x h => by simp [e x h]⟩

variable (p V) in
theorem exists_lattices (lv : IsLevelSubgroup p U) (off : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅) : ∃ E : (GA K N ⧸ Tr.off S U →₀ indSub 𝔅 V) ≃ₗ[R] coef S U (indSub 𝔅 V),
    ∀ z a, (E z).1 a = (z a).1 a := by
  have cg (u : indSub 𝔅 V) {a b} (e : part S a = part S b) : u.1 a = u.1 b := by
    have k (a) : u.1 a = u.1 (part S a) := by simpa [part_mul_compl] using u.2.1 _ (off a) (part S a)
    rw [k a, e, ← k]
  have mk {a b : GA K N} (e : part Sᶜ a = part Sᶜ b) : (a : GA K N ⧸ Tr.off S U) = b := QuotientGroup.eq.2 (by simp [Tr.mem_off, e, U.one_mem])
  let G : (GA K N ⧸ Tr.off S U →₀ indSub 𝔅 V) →ₗ[R] GA K N → V := ⟨⟨fun z a => (z a).1 a, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hG (z a) : G z a = (z a).1 a := rfl
  clear_value G
  have mem (z) : G z ∈ coef S U (indSub 𝔅 V) := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add _ _ a b => simpa using add_mem a b
    | single l u =>
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective l
    have base (u : indSub 𝔅 V) : (fun a => if a ∈ Tr.off S U then u.1 a else 0) ∈ coef S U (indSub 𝔅 V) := by
      refine ⟨fun x => ?_, fun k hk a => if_congr ?_ (cg u (by simp [part_part])) rfl, ?_, _, lv.isCompact, fun a n => if_neg n⟩
      · simp only [mul_mem_cancel_right (Tr.part_mem_off subset_rfl)]
        split_ifs
        exacts [by convert left_mem u.2 x⁻¹ using 2; exact cg u (by simp [part_part]), Submodule.zero_mem _]
      · simp [Tr.mem_off, part_part, mul_mem_cancel_right (lv.part Sᶜ k hk)]
      · filter_upwards [(Tr.isOpen_off (S := S) lv).mem_nhds (one_mem _), u.2.2.1] with x hx e a
        simp [Subgroup.mul_mem_cancel_left _ hx, e]
    convert BorelIwasawa.coef_left (base (indRho 𝔅 V x⁻¹ u)) x⁻¹ using 2 with a
    by_cases n : x⁻¹ * a ∈ Tr.off S U <;> simp [hG, Finsupp.single_apply, QuotientGroup.eq, n]
  refine ⟨.ofBijective (G.codRestrict _ mem) ⟨fun z z' e => ?_, fun ⟨f, m⟩ => ?_⟩, hG⟩
  · ext l a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective l
    have e : G z (mix S (a, x)) = G z' (mix S (a, x)) := congr($(e).1 _)
    rwa [hG, hG, mk (b := x) (by simp), cg _ (b := a) (by simp), cg (z' _) (b := a) (by simp)] at e
  obtain ⟨ι, _, o, r⟩ := Tr.exists_reps lv m
  refine ⟨.ofSupportFinite (fun l => ⟨_, m.1 (part Sᶜ l.out)⟩) ((Set.finite_range fun i => QuotientGroup.mk (o i)).subset fun l n => ?_),
    Subtype.ext (funext fun a => (hG _ a).trans ?_)⟩
  · obtain ⟨a, n⟩ := ne_iff.1 (mt Subtype.ext n)
    exact (r.cover _ n).imp fun i h => (QuotientGroup.eq.2 h).trans ((mk (by simp [part_part])).trans l.out_eq')
  · obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (Tr.off S U) a
    simp only [Finsupp.ofSupportFinite_coe, e]
    rw [← m.2.1 _ (Tr.mem_off.1 u.2) a]
    exact congrArg f (by rw [Tr.eq_iff S]; simp [part_part])


theorem proj_chains [st : IsSt p R] (lv : IsLevelSubgroup p U) (V : Rep.{0} R (GA K N)) (hV : IsMod S V) :
    Module.Projective R (X.sys (coef S U (indSub (idRel N R S) V)) A).Ch := by
  obtain ⟨_, _, -⟩ := st
  obtain ⟨E₀, -⟩ := ExactFreeChains.exists_id (S := S) (V := V) ⟨hV.1, hV.3⟩
  have := hV.2
  have : Module.Free R (indSub (idRel N R S) V) := .of_equiv E₀
  obtain ⟨E, -⟩ := exists_lattices p V lv (S := S) (𝔅 := idRel N R S) ExactFreeChains.off_id
  have := Module.Free.of_equiv E
  have v : (X.sys (coef S U (indSub (idRel N R S) V)) A).Valid := X.valid_sys
  exact v.projective fun s _ => by
    have := ExactFreeChains.flat_quot ((vanish R V (X.alive A s)).comap (coef S U (indSub (idRel N R S) V)).subtype) fun g n =>
      ⟨⟨⟨fun f => ⟨_, cut_mem (fun b m => m.2 ▸ isUnit_one) f.2 g.2⟩, fun _ _ => by ext; simp [ite_add_ite]⟩, fun _ _ => by ext; simp⟩,
        Subtype.ext (funext fun _ => ite_eq_right_iff.2 Eq.symm), fun f a m => if_pos (n a m)⟩
    have : Module.Flat R ((X.sys (coef S U (indSub (idRel N R S) V)) A).Stalk s) := this
    have : Module.Free R ((X.sys (coef S U (indSub (idRel N R S) V)) A).Stalk s) := by apply ArtinAllFields.Top.HomotopyCayleyHamilton.free_of_flat
    infer_instance

end ArtinAllFieldsProofs.NeatLevelResolution.CoefficientLatticeDecomposition
