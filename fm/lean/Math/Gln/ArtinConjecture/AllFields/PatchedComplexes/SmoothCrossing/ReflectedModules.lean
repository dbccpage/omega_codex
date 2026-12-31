import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.LowerTori
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.Reflection
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.SpecialPointSaturation.Saturation
namespace ArtinAllFields.CyclicPatchedModules.SmoothCrossing
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n m : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}
  {v : S.primes} {i : Fin (n + 2)} {ρ : σ.B →+* σ.B} {e : ℕ → Bool} {a : At Pa σ 𝔤 c} {r : a.R →+* a.R}

namespace ReflectedModules
variable {N : ℕ} {R : Type} [CommRing R]
open scoped Classical

theorem proj_perm (s : Equiv.Perm (Fin N)) (t l u) : S.proj u (S.perm v s t l) = S.proj u (t (if u = v then s⁻¹ l else l)) := by
  show S.proj u (S.part {v}ᶜ (t l) * S.part {v} (t (s⁻¹ l))) = _
  by_cases e : u = v <;> simp [S.proj_part, e]

theorem perm_head (le : m ≤ N) (i k : Fin m) : (S.perm v (.swap (i.castLE le) (k.castLE le))).comp (head S m N) = (head S m N).comp (S.perm v (.swap i k)) := by
  refine ContinuousMonoidHom.ext fun t => funext fun l => S.ext_proj fun u => (proj_perm ..).trans ?_
  show S.proj u (head S m N t _) = S.proj u (head S m N (S.perm v _ t) l)
  by_cases h : l.1 < m
  · obtain ⟨l, rfl⟩ : ∃ x : Fin m, x.castLE le = l := ⟨⟨l, h⟩, rfl⟩
    have this (t) (l : Fin m) : head S m N t (l.castLE le) = t l := dif_pos l.2
    rw [this, proj_perm, Equiv.swap_inv, Equiv.swap_inv, (Fin.castLE_injective le).swap_apply, ← apply_ite, this]
  · rw [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact h i.2) (by rintro rfl; exact h k.2), ite_self]
    have this (t) : head S m N t l = 1 := dif_neg h
    rw [this, this]

theorem bdry_perm (x : Pt O (S.Tor N) R) (s) : (bdryAll S O N).map (x.pull (S.perm v s)) = (bdryAll S O N).map x := by
  simp only [bdryAll, ← Ideal.mapHom_apply, map_prod]
  refine Finset.prod_equiv (Equiv.piCongrRight fun u => (if u = v then s else 1).finsetCongr) (by simp [IsFamily]) fun I _ => ?_
  simp only [Ideal.mapHom_apply, famIdeal, Pt.map_augIdeal, Set.image_image, Pt.chr_pull]
  refine congrArg _ (Set.image_congr' fun h => congrArg (fun t => (x.chr t : R) - 1) (funext fun l => S.ext_proj fun u => ?_))
  rw [proj_perm]
  by_cases e : u = v <;> simp [torusElementOfFamily, S.proj_part, e, Equiv.Perm.one_def]

theorem coll_le {K : Ideal σ.B} : σ.coll v i ≤ K ↔ ∀ x, (σ.δ.chr (S.coroot v i j.succ x) : σ.B) - 1 ∈ K := by
  refine Ideal.span_le.trans (Set.range_subset_iff.trans (forall_congr' fun x => ?_))
  rw [Iff.comm, ← K.mul_unit_mem_iff_mem (σ.δ.chr (S.emb j.succ (S.incl v.1 x))).isUnit, sub_one_mul, ← Units.val_mul, ← map_mul,
    show S.coroot v i j.succ x = S.emb i (S.incl v.1 x) / S.emb j.succ (S.incl v.1 x) by first | rfl | (rw [div_eq_mul_inv]; rfl), div_mul_cancel]
  simp [Spot.u]

theorem map_eq (h : Refl a v i ρ r) : (σ.δ.map a.f).map r = (σ.δ.map a.f).pull (S.perm v (.swap i j.succ)) :=
  RingHom.ext fun x => (h.comm _).trans congr(a.f ($(h.sp.map) x))

theorem tors_le (h : Refl a v i ρ r) : ((tors O _).map (σ.δ.map a.f)).map r ≤ (tors O _).map (σ.δ.map a.f) := by
  rw [Ideal.map_map, ← Pt.map, map_eq h, tors, Pt.map_augIdeal, Pt.map_augIdeal]
  exact Ideal.span_mono (Set.image_subset_iff.2 fun t m => ⟨S.perm v (.swap i j.succ) t, (S.perm v _).toMonoidHom.isOfFinOrder m, by simp [Pt.chr_pull]⟩)

theorem exists_perm (h : Refl a v i ρ r) (lo : j.1 + 2 ≤ m) (hi : m ≤ n + 2) :
    ∃ s, (S.perm v (.swap i j.succ)).comp (head S m _) = (head S m _).comp (S.perm v s) :=
  ⟨_, perm_head hi ⟨i, Nat.lt_trans h.sp.lt lo⟩ ⟨j + 1, lo⟩⟩

theorem swap (h : Refl a v i ρ r) (H : IsReal Pa Th) (lo : j.1 + 2 ≤ m) (hi : m ≤ n + 2) {𝒮 : Set (S.Fam m)} (sup : S.IsSupport 𝒮) (ign : S.Ignores 𝒮 v) {b}
    (hb : ∀ I, S.IsFamily I → ¬ (I ∈ S.ends e m ↔ I ∈ 𝒮) → b ∈ S.famIdeal O I) :
    ∃ k : ℕ, ∀ x ∈ a.T₀ e m, ((σ.δ.map a.f).pull (head S m _) b * r ((σ.δ.map a.f).pull (head S m _) b)) ^ k * r x ∈ a.T₀ e m := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have g := good_head H a e (by omega) hi
  obtain ⟨w, hw, -, th⟩ := g.exists_word H.imports g a.sec
  obtain ⟨val, df⟩ := g.defines H.imports hw
  obtain ⟨s, hs⟩ := exists_perm h lo hi
  have fix (t) : S.perm v s (torMap _ c t) = torMap _ c t := funext fun l => S.ext_proj fun u => by
    rw [proj_perm]; split_ifs with e
    exacts [by subst e; exact (h.av _).trans (h.av _).symm, rfl]
  obtain ⟨k, hk, -⟩ := H.imports.swap σ.large.toFull sup ign hb (τ := S.perm v (.swap i j.succ)) (fun x => congr($(ArtinAllFieldsProofs.ConjugatedBruhatMaps.perm_perm v i j.succ) x))
    (fun k l hl => ⟨hw.letter k l hl, funext fun g => by
      obtain ⟨x, e⟩ := (AlgHom.mem_range _).1 (th a.through k l hl g)
      rw [Function.comp_apply, ← e, push_push]
      exact congrArg (push O · x) (ContinuousMonoidHom.ext fun t => congr($hs (torMap _ c t)).trans (congrArg (head S _ _) (fix t)))⟩) h.pt h.invol rfl h.deep hs df
  rw [base_pt] at hk
  refine ⟨k, fun x m => ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 m
  rw [map_add, mul_add]
  exact Submodule.add_mem_sup (hk y hy) (Ideal.mul_mem_left _ _ (tors_le h (Ideal.mem_map_of_mem r hz)))

theorem exists_greatest [IsNoetherianRing R] (B T : Ideal R) : ∃ M, ∀ K, (∃ k : ℕ, B ^ k * K ≤ T) ↔ K ≤ M := by
  obtain ⟨M, h⟩ := exists_maximal_of_wellFoundedGT (fun K => ∃ k : ℕ, B ^ k * K ≤ T) ⟨T, 0, by simp⟩
  obtain ⟨l, hl⟩ := h.1
  refine ⟨M, fun K => ⟨fun ⟨k, hk⟩ => le_sup_left.trans (h.2 (y := K ⊔ M) ⟨k + l, ?_⟩ le_sup_right), fun k => ⟨l, (Ideal.mul_mono_right k).trans hl⟩⟩⟩
  rw [Ideal.mul_sup]
  exact sup_le ((Ideal.mul_mono_left (Ideal.pow_le_pow_right le_self_add)).trans hk) ((Ideal.mul_mono_left (Ideal.pow_le_pow_right le_add_self)).trans hl)

theorem exists_pow [IsNoetherianRing R] {A : Type} [CommRing A] {B : Ideal A} {T : Ideal R} (f : A →+* R) (r : R →+* R) (e : B.map (r.comp f) = B.map f)
    (h : ∀ b ∈ B, ∃ k : ℕ, ∀ x ∈ T, (f b * r (f b)) ^ k * r x ∈ T) : ∃ k : ℕ, B.map f ^ k * T.map r ≤ T := by
  refine (Ideal.exists_pow_le_of_le_radical_of_fg (I := B.map f) (J := T.colon (T.map r)) ?_ (IsNoetherian.noetherian _)).imp fun k l =>
    Ideal.mul_le.2 fun _ m => Submodule.mem_colon.1 (l m)
  rw [Ideal.radical_eq_sInf, le_sInf_iff]
  rintro P ⟨le, pr⟩
  rw [Ideal.map, Ideal.colon_span] at le
  have := (Ideal.subset_union (I := B) (J := P.comap f) (K := P.comap (r.comp f))).1 fun b m => (h b m).elim fun k h =>
    pr.mem_or_mem (pr.mem_of_pow_mem k (le (Submodule.mem_colon.2 (Set.forall_mem_image.2 h))))
  simpa only [← Ideal.map_le_iff_le_comap, e, or_self] using this
end ReflectedModules

theorem exists_refl (a : At Pa σ 𝔤 c) (sp : σ.IsReflectionTransition v i ρ) (deep : v.1.place.IsDeep F.G) (av : ∀ g, S.proj v (c g) = 1) (off : σ.Off (j + 1) (𝔤.comap σ.π))
    (coll : σ.coll v i ≤ 𝔤.comap σ.π) : ∃ r, Refl a v i ρ r := by
  have hp : (p : a.R) ∈ maximalIdeal a.R := by
    simpa only [map_natCast] using Ideal.mem_comap.1 ((a.good fun _ => true).global (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
  have hB : (p : σ.B) ∈ maximalIdeal σ.B := fun u => hp (by simpa using u.map a.f)
  have eq : σ.coll v i = (augIdeal O (.range (S.coroot v i j.succ))).map σ.δ := eq_of_forall_ge_iff fun K => by
    rw [ReflectedModules.coll_le, Pt.map_augIdeal, Ideal.span_le, Set.image_subset_iff, Set.range_subset_iff]; rfl
  have le := coll.trans a.centre.ge
  have le' := Ideal.map_le_iff_le_comap.2 le
  obtain ⟨r, pt, inv, cg⟩ := exists_reflection (y := a.pt)
    (by rw [base_pt]; exact ⟨a.cnl, a.stalk.surj, a.stalk.etale.comp σ.stalk.etale, σ.stalk.flat.comp a.stalk.flat⟩) hp v i j.succ (I := (σ.coll v i).map a.f)
    (by rw [eq, base_pt, Ideal.map_map]; rfl) (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' le')
  obtain ⟨s, st, -, sg⟩ := exists_reflection (y := a.y) (by rw [a.base_eq]; exact σ.stalk) hB v i j.succ (I := σ.coll v i) (by rwa [a.base_eq])
    (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' le)
  obtain rfl : s = ρ := σ.stalk.etale.ext (maximalIdeal _) (Ideal.le_radical hB)
    (.trans (by rw [← a.base_eq]; exact RingHom.ext fun x => congr($st fun _ => x)) sp.map.symm) fun b => by
      simpa using sub_mem (le_maximalIdeal Ideal.IsPrime.ne_top' (le (sg b))) (sp.res b)
  refine ⟨r, sp, deep, av, off, coll, pt, RingHom.congr_fun (σ.stalk.etale.ext (maximalIdeal _) (Ideal.le_radical hp) (x := r.comp a.f) (y := a.f.comp s) ?_ fun b => ?_), inv, cg⟩
  · rw [← a.base_eq]; exact RingHom.ext fun x => congr($pt fun _ => x).trans congr(a.f ($st fun _ => x)).symm
  · simpa using sub_mem (le' (cg (a.f b))) (Ideal.mem_comap.1 (le (sg b)))

theorem Refl.coll_le (h : Refl a v i ρ r) : σ.coll v i ≤ σ.I ⊔ σ.I.map ρ := ReflectedModules.coll_le.2 fun x => by
  obtain ⟨u, m, e⟩ : ∃ u ∈ S.U, S.proj v u = x := ⟨S.incl v.1 x / c (S.art (S.incl v.1 x)), show S.art _ = 1 by rw [map_div, a.sec, div_self'],
    by rw [map_div, h.av, div_one, S.proj_incl]⟩
  have k : (σ.δ.chr (S.emb j.succ u) : σ.B) - 1 ∈ σ.I := by rw [Spot.I, Fld.Lev.GlobalCharacterIdeal, Pt.map_augIdeal]; exact Ideal.subset_span ⟨_, ⟨u, m, rfl⟩, rfl⟩
  have := sub_mem (Ideal.mem_sup_right (Ideal.mem_map_of_mem ρ k)) (Ideal.mem_sup_left k)
  rw [map_sub, ρ.map_one, sub_sub_sub_cancel_right, ← Pt.coe_chr_map, h.sp.map, Pt.chr_pull, ArtinAllFieldsProofs.ConjugatedBruhatMaps.perm_swap, map_mul, Units.val_mul, ← mul_sub_one,
    Ideal.unit_mul_mem_iff_mem _ (Units.isUnit _), show S.emb j.succ u = Pi.mulSingle j.succ u from rfl, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h.sp.lt.ne] at this
  simpa only [map_one, div_one, e] using this

theorem Refl.agree (h : Refl a v i ρ r) (H : IsReal Pa Th) (e) (lo : j.1 + 2 ≤ m) (hi : m ≤ n + 2) : ∃ k : ℕ, a.bdry m ^ k * all a r m ≤ a.T₀ e m := by
  obtain ⟨M, hM⟩ := ReflectedModules.exists_greatest (a.bdry m) (a.T₀ e m)
  refine (hM _).2 (iSup_le fun e' => ?_)
  obtain ⟨k, hk⟩ := a.agree H e' e (by omega) hi
  replace hk : a.bdry m ^ k * a.T₀ e' m ≤ a.T₀ e m := (Ideal.mul_sup ..).trans_le (sup_le_sup hk (Ideal.mul_le_inf.trans inf_le_right))
  obtain ⟨s, hs⟩ := ReflectedModules.exists_perm h lo hi
  obtain ⟨l, hl⟩ := ReflectedModules.exists_pow (B := bdryAll S O m) (T := a.T₀ e' m) ((σ.δ.map a.f).pull (head S m _)) r (by
      show Ideal.map (((σ.δ.map a.f).map r).pull _) _ = _
      rw [ReflectedModules.map_eq h, Pt.pull_pull, hs, ← Pt.pull_pull, ReflectedModules.bdry_perm])
    fun b mem => ReflectedModules.swap h H lo hi (𝒮 := .univ) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) fun I f _ =>
      Ideal.le_of_dvd (show S.famIdeal O I ∣ bdryAll S O m from Finset.dvd_prod_of_mem _ (by simpa using f)) mem
  exact sup_le ((hM _).1 ⟨k, hk⟩) ((hM _).1 ⟨k + l, by rw [pow_add, mul_assoc]; exact (Ideal.mul_mono_right hl).trans hk⟩)

theorem Refl.fixed (h : Refl a v i ρ r) (H : IsReal Pa Th) (he : e (j + 1) ↔ v.1.place ∉ E.P) : ∀ x ∈ a.T₀ e (j + 2), r x ∈ a.T₀ e (j + 2) := by
  obtain ⟨𝒮, b, sup, ign, u, hb⟩ := ArtinAllFieldsProofs.SpecialPointSaturation.at_sat a h.sp h.off h.coll he
  obtain ⟨k, hk⟩ := ReflectedModules.swap h H le_rfl (by omega) sup ign hb
  exact fun x m => (Ideal.unit_mul_mem_iff_mem _ ((u.mul (u.map r)).pow k)).1 (hk x m)

end ArtinAllFields.CyclicPatchedModules.SmoothCrossing
