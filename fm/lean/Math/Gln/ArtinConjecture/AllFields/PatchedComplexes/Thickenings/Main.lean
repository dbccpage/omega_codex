import Gln.ArtinConjecture.AllFields.PatchedComplexes.Thickenings.Zariski
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Thickenings.SpecialPoint
namespace ArtinAllFields.CyclicPatchedModules.Thickenings
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O R B : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing B]
  {Pa : Patched E O} {Th : Theory E O}
open ArtinAllFields.CyclicPatchedModules.OneModule₂ (mem_eq self_mem)

set_option maxHeartbeats 1000000 in
theorem thick (H : IsReal Pa Th) {σ : Spot Th S (Fin.last n)} (s : σ.Seed) : s.ThickMoves := by
  intro R _ _ f fl cen N hN
  have P := H.partI
  obtain ⟨pr, lo, hi⟩ := generic P s
  have gd := s.good P
  have ce : (maximalIdeal s.X).comap s.φ = ((maximalIdeal s.D).comap s.ψ).comap σ.π :=
    Ideal.ext fun b => (Sh.seed_res s).symm.trans (residue_eq_zero_iff _)
  have seed : S.IsSeedPt (((maximalIdeal s.X).comap s.φ).comap σ.δ) := s.sheet.on.near.seed
  rw [ce] at cen seed
  have hp : (p : R) ∈ maximalIdeal R := map_natCast f p ▸ cen.ge (plus_le gd.le self_mem)
  have zar {𝔤 c} (a : At Pa σ 𝔤 c) (g : σ.eis.Good 𝔤) {𝔢} (l : σ.eis.J ≤ 𝔢) (l₁ : 𝔢 ≤ 𝔤) (l₂ : 𝔢 ≤ (maximalIdeal s.D).comap s.ψ) (k : ℕ) :=
    exists_pair H a g gd seed f cen (X := RingHom.ker σ.π * σ.I ⊔ Ideal.span {(p : σ.B) ^ (k + 1)}) (Ideal.map_le_iff_le_comap.2 <|
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 ⟨k + 1, by rw [map_natCast]; exact self_mem⟩) <| iSup₂_le fun i h x m => by
        obtain rfl : i = (Fin.last n).succ := Fin.ext (le_antisymm i.is_le h)
        have m := Ideal.mem_map_of_mem σ.δ m
        exact ⟨2, by rw [sq]; exact Ideal.mem_sup_left (Ideal.mul_mem_mul ((low_le σ).2 m) m)⟩)
      (LocalRingTheory.sup_le' ((Ideal.mul_le_inf.trans inf_le_left).trans (Ideal.ker_le_comap _)) (Ideal.pow_mem_of_mem _ (plus_le l self_mem) _ k.succ_pos))
      (Ideal.comap_mono l₁) (Ideal.comap_mono l₂)
  simp only [← map_sup', map_pow, map_natCast, ← sup_assoc, ← hN] at zar
  have sec := (P.hypU σ.large).artin_section
  obtain ⟨a⟩ := exists_at_good H sec gd
  obtain ⟨t, un⟩ : ∃ t, σ.eis.dL t ∉ (maximalIdeal s.D).comap s.ψ := not_forall.1 fun h =>
    let ⟨_, _, k⟩ := gd.indep; k (sub_mem (Ideal.mul_mem_right _ _ (h _)) (Ideal.mul_mem_right _ _ (h _)))
  obtain ⟨li, lw⟩ := at_good H a gd un
  have z (k : ℕ) : ∃ Z : Ideal σ.B, a.T (fun _ => true) (n + 2) ⊔ (RingHom.ker σ.π * σ.I).map a.f ⊔ Ideal.span {(p : a.R) ^ (k + 1)} = Z.map a.f ∧
      N ⊔ Ideal.span {(p : R) ^ (k + 1)} = Z.map f :=
    (zar a gd gd.le le_rfl le_rfl k).imp fun _ ⟨_, x, y, e⟩ => ⟨x, y.trans (e f cen.le).symm⟩
  have same := a.centre.trans cen.symm
  replace li := Line.carry hp a.stalk.flat same z fl li
  have mt : σ.u (Fin.last n).succ t ∈ σ.I := Sh.u_mem _ t.2.1
  refine ⟨fun r => ?_, fun x hx y hy => ?_, fun 𝔤 g le v un b m k => ?_⟩
  · rw [plus_eq]
    refine ⟨fun h => krull_p hp fun k => li.ann k r (Ideal.mem_sup_left (mem_eq (h _ mt) (mul_comm ..))), fun h b m => ?_⟩
    obtain ⟨γ, e⟩ := OneModule₂.mem_sup.1 (li.gen (Ideal.mem_map_of_mem f m))
    exact mem_eq (add_mem (N.mul_mem_left r e) (N.mul_mem_left γ (li.kill (Ideal.mul_mem_mul h (Ideal.mem_span_singleton_self _))))) (by ring)
  · exact carry hp a.stalk.flat same z _ _ Ideal.map_comap_le (Ideal.mem_map_of_mem f (Ideal.mem_comap.2 (lw x hx y hy)))
  obtain ⟨a⟩ := exists_at_good H sec g
  obtain ⟨e, -, hq⟩ := F.q_spec
  obtain ⟨Z, Z', z, z', eq⟩ := zar a g lo le hi (e + k)
  have := sup_le_sup_right (le_sup_left.trans z.le) _ ((at_good H a g un).1.gen (Ideal.mem_map_of_mem _ m))
  rw [map_sup'] at this
  obtain ⟨d, no, h⟩ := flat_mem a.stalk.flat this
  obtain ⟨r, h⟩ := OneModule₂.mem_sup.1 h
  refine ⟨d, a.centre ▸ no, r, ?_⟩
  rw [mul_comm r]
  have mx : _ ∈ σ.I := sub_mem (σ.I.mul_mem_left d m) (σ.I.mul_mem_right r (Sh.u_mem (Fin.last n).succ v.2.1))
  generalize d * b - σ.u (Fin.last n).succ v * r = x at h mx
  obtain ⟨c, hc, h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (s.𝔢.comap σ.π).primeCompl _ _ _).1
    ((eq (algebraMap σ.B (Localization.AtPrime (s.𝔢.comap σ.π))) Localization.AtPrime.comap_maximalIdeal.le).le (Ideal.mem_map_of_mem _ h))
  obtain ⟨γ, hγ⟩ := OneModule₂.mem_sup.1 (li.gen (Ideal.mem_map_of_mem f mx))
  have := reg_seed P s fl cen hc hq (k + 1) γ (li.ann (e + k) _
    (mem_eq (sub_mem (z'.ge (Ideal.mem_map_of_mem f h)) (Ideal.mem_sup_left (N.mul_mem_left (f c) hγ))) (by rw [map_mul]; ring)))
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  exact mem_eq (add_mem (Ideal.mem_sup_left hγ) (li.mul_mem (Ideal.mem_map_of_mem f mt)
    (sup_le_sup_left (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow (p : R) (show k ≤ e + (k + 1) by omega))) _ this))) (by ring)

end ArtinAllFields.CyclicPatchedModules.Thickenings
