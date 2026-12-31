import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolVanishingDefs
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
namespace ArtinAllFields.EisensteinLadder.Sds
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O : Type} [CommRing O]
  {n : ℕ} {S T : F.Lev} {S' : F'.Lev} {z : Sd F O n} {w : Place p}

def sp (z : Sd F O n) (S : F.Lev) (i j : Fin (n + 1)) : Ideal S.Λ := RingHom.ker (S.ev (z.χ i / z.χ j))

instance ratioPrime_isPrime (i j) : (sp z S i j).IsPrime := RingHom.ker_isPrime _

theorem p_mem_ratioPrime (i j) : (p : S.Λ) ∈ sp z S i j := (map_natCast (S.ev _) p).trans (CharP.cast_eq_zero _ _)

theorem div_one_mem (z : Sd F O n) (i j g) : ((z.χ i / z.χ j) g : z.B) - 1 ∈ maximalIdeal z.B := by
  convert Ideal.mul_mem_right (↑(z.χ j g)⁻¹) _ (sub_mem (z.one i g) (z.one j g)) using 1
  simp [div_eq_mul_inv, sub_mul]

theorem has_div (h : ∀ i, S.Has (z.χ i)) (i j) : S.Has (z.χ i / z.χ j : F.G →* z.Bˣ) := fun g hg => by simp [h _ g hg]

theorem small (h : ∀ i, S.Has (z.χ i)) (i j) : Pt.Small p (S.desc (z.χ i / z.χ j)) :=
  ⟨maximalIdeal z.B, inferInstance, by rw [CharP.cast_eq_zero]; exact zero_mem _, fun c => by
    rw [← S.toCl_out c, S.desc_toCl (has_div h i j)]; exact div_one_mem z _ _ _⟩

theorem of_sub_one_mem_sp_iff (h : ∀ i, S.Has (z.χ i)) {i j} (g) : of ℤ_[p] (S.toCl g) - 1 ∈ sp z S i j ↔ z.χ i g = z.χ j g := by
  rw [sp, RingHom.mem_ker, map_sub, map_one, sub_eq_zero, Fld.Lev.ev, Pt.ofChr_of _ (small h i j), S.desc_toCl (has_div h i j),
    Units.val_eq_one, MonoidHom.div_apply, div_eq_one]

theorem collides_sp_iff (h : ∀ i, S.Has (z.χ i)) {i j} : S.Collides (sp z S i j) w ↔ ∀ g : F.G, ↑g ∈ w.D → z.χ i g = z.χ j g :=
  forall₂_congr fun g _ => of_sub_one_mem_sp_iff h g

theorem map_toCl (le : F' ≤ F) (hs : S.set ⊆ S'.set) (g : F'.G) : Cl.map (K := F.G) le hs (S'.toCl g) = S.toCl (Fld.res le g) := by
  rw [← cl_coe g, Cl.map_cl _ _ g.2]; exact cl_coe (Fld.res le g)

theorem has_res (h : ∀ i, S.Has (z.χ i)) (le : F' ≤ F) (hs : S.set ⊆ S'.set) (i) : S'.Has ((z.res le).χ i) := fun g hg =>
  (S.desc_toCl (h i) (Fld.res le g)).symm.trans <| by
    rw [← map_toCl le hs, show S'.toCl g = 1 from (QuotientGroup.eq_one_iff g).2 hg, map_one, map_one]

theorem comap_push_sp (h : ∀ i, S.Has (z.χ i)) (le : F' ≤ F) (hs : S.set ⊆ S'.set) (i j) :
    (sp z S i j).comap (push ℤ_[p] (Cl.map (K := F.G) (L := F'.G) le hs)).toRingHom = sp (z.res le) S' i j := by
  refine congrArg RingHom.ker ((Pt.ofChr_pull _ _ (small h i j)).trans (congrArg _ (MonoidHom.ext fun c => ?_)) :
    (S.ev (z.χ i / z.χ j)).pull (Cl.map (K := F.G) (L := F'.G) le hs) = Pt.ofChr (padicIntHom p z.B) (S'.desc ((z.res le).χ i / (z.res le).χ j)))
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ c
  exact (congrArg (S.desc _) (map_toCl le hs g)).trans ((S.desc_toCl (has_div h i j) _).trans (S'.desc_toCl (has_div (has_res h le hs) i j) g).symm)

theorem comap_down_sp (h : ∀ i, S.Has (z.χ i)) (le : S ≤ T) (i j) : (sp z S i j).comap (BaseChange₃.down le) = sp z T i j := comap_push_sp h le_rfl le i j

theorem comap_norm_sp (h : ∀ i, S.Has (z.χ i)) (le : F' ≤ F) (i j) : (sp z S i j).comap (BaseChange₃.norm S le) = sp (z.res le) (S.above le) i j :=
  comap_push_sp (S' := S.above le) h le le_rfl i j

theorem eq_one_of_pow {x : z.B} (h : x - 1 ∈ maximalIdeal z.B) {m : ℕ} (hm : m ≠ 0) (e : x ^ m = 1) : x = 1 := by
  obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p (Fact.out : p.Prime).ne_one
  rw [ExpChar.pow_prime_pow_mul_eq_one_iff, ← sub_eq_zero, ← geom_sum_mul, mul_eq_zero] at e
  have r : residue _ x = 1 := Ideal.Quotient.eq.2 h
  exact sub_eq_zero.1 <| e.resolve_left fun e => (((CharP.isUnit_natCast_iff (R := z.B) Fact.out).2 hb).map (residue _)).ne_zero
    (by simpa [r] using congrArg (residue _) e)

theorem exists_injective (z : Sd F O n) (D : Subgroup F.G) (h : ∀ i j, (∀ g ∈ D, z.χ i g = z.χ j g) → i = j) :
    ∃ g ∈ D, Function.Injective fun i => z.χ i g := by
  by_contra! no
  let H (s : Fin (n + 1) × Fin (n + 1)) := ((z.χ s.1 / z.χ s.2).comp D.subtype).ker
  obtain ⟨s, ne, fi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (H := H) (g := fun _ => 1) (s := {s | s.1 ≠ s.2})
    (Set.eq_univ_of_forall fun g => by
      obtain ⟨i, j, e, ne⟩ := Function.not_injective_iff.1 (no g g.2)
      exact Set.mem_iUnion₂.2 ⟨(i, j), by simpa, g, div_eq_one.2 e, one_mul g⟩)
  refine (Finset.mem_filter.1 ne).2 (h _ _ fun g hg => div_eq_one.1 (Units.ext (eq_one_of_pow (div_one_mem z _ _ g) fi.1 ?_)))
  rw [← Units.val_pow_eq_pow_val, Units.val_eq_one]
  exact (map_pow (z.χ s.1 / z.χ s.2) g _).symm.trans ((H s).pow_index_mem ⟨g, hg⟩)

variable [IsCoef p O]

theorem ratios_pt (hS : S.Full) (h : ∀ i, S.Has (z.χ i)) : S.ratios (z.pt S) = sp z S := (ratios_sum (BaseChange₃.hypU_of_full hS) z.ι h z.one ⊥).1

theorem isAt (f1 : F.F1) (deep : S.IsDeep) (hS : S.Large) (h : ∀ i, S.Has (z.χ i)) (s : S.IsSeed (sp z S)) (c : S.IsChain (sp z S)) : z.IsAt S := by
  rw [← ratios_pt hS.toFull h] at s c
  exact ⟨⟨f1, deep, hS, ⟨RingHom.ker_isPrime _, sup_le ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 (by simp)))
    (iSup_le (ratios_sum (BaseChange₃.hypU_of_full hS.toFull) z.ι h z.one ⊥).2), s⟩, c⟩, h⟩

theorem seed (h : z.IsAt S) : S.IsSeed (sp z S) := ratios_pt h.large.toFull h.has ▸ h.seed.seed
theorem chain (h : z.IsAt S) : S.IsChain (sp z S) := ratios_pt h.large.toFull h.has ▸ h.chain

theorem exists_chars {B : Type} [CommRing B] [CA.IsCNL B] [IsDomain B] (x : Pt O (S.Tor (n + 1)) B) {𝔰} (h : IsChainPt 𝔰) (e : RingHom.ker x = 𝔰)
    (l : ∀ a ∈ maximalIdeal _, x a ∈ maximalIdeal B) :
    ∃ (_ : CharP B p) (ι : O →+* B) (χ : _) (one : _), letI z : Sd F O n := ⟨ι, χ, one⟩; z.IsAt S ∧ z.pt S = 𝔰 ∧ Pt.ofChr ι (S.sum χ) = x := by
  subst e
  have hp : (p : B) = 0 := (map_natCast x p).symm.trans (h.seed.eis_le p_mem_eis)
  have := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  have one (a) : (x.chr a : B) - 1 ∈ maximalIdeal B := by
    simpa only [map_sub, map_one, Pt.coe_chr] using l (of O a - 1) fun u => by simpa using u.map (aug O _)
  let χ (i) : F.G →* Bˣ := x.chr.comp ((S.glob i).comp S.toCl).toMonoidHom
  have has (i) : S.Has (χ i) := fun g hg => by
    change x.chr (S.glob i (S.toCl g)) = 1
    rw [show S.toCl g = 1 from (QuotientGroup.eq_one_iff g).2 hg, map_one, map_one]
  have sum : S.sum χ = x.chr := MonoidHom.pi_ext fun i a => (sum_emb χ i a).trans <| by
    rw [← S.toCl_out (S.art a), S.desc_toCl (has i)]
    change x.chr (S.emb i (S.sec (S.toCl _))) = x.chr (S.emb i a)
    rw [← div_eq_one, ← map_div, ← map_div]
    exact IU_le_ker_iff.1 ((IU_le_eis_ideal i).trans h.seed.eis_le) _ (by simp [S.mem_U, (BaseChange₃.hypU_of_full h.large.toFull).artin_section])
  have e := x.ofChr_chr (p := p) ⟨maximalIdeal B, inferInstance, hp ▸ zero_mem _, one⟩
  rw [← sum] at e
  exact ⟨this, _, χ, fun _ _ => one _, ⟨(congrArg (fun y => IsChainPt (RingHom.ker y)) e).mpr h, has⟩, congrArg RingHom.ker e, e⟩

end ArtinAllFields.EisensteinLadder.Sds
