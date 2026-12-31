import Gln.ArtinConjecture.AllFields.PatchedComplexes.DeepPrimes.Unit
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.ReflectedModules
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.Admissible
namespace ArtinAllFields.CyclicPatchedModules.DeepPrimes₂
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n m : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}
  {v : S.primes} {i : Fin (n + 2)} {ρ : σ.B →+* σ.B} {Y : σ.Λ}
  {a : At Pa σ 𝔤 c} {s : σ.Seed} {r : a.R →+* a.R}

theorem perm_fix (π) {t : S.Tor m} (h : ∀ l, S.proj v (t l) = 1) : S.perm v π t = t := funext fun l => S.ext_proj fun u => by
  rw [SmoothCrossing.ReflectedModules.proj_perm]; split_ifs with e
  exacts [by subst e; rw [h, h], rfl]

theorem fix_u (sp : σ.IsReflectionTransition v i ρ) {x} (h : S.proj v x = 1) (l) : ρ (σ.u l x) = σ.u l x := by
  rw [Spot.u, map_sub, ρ.map_one, ← Pt.coe_chr_map, sp.map, Pt.chr_pull, perm_fix]
  intro k
  rw [show S.emb l x = Pi.mulSingle l x from rfl, Pi.mulSingle_apply]; split_ifs
  exacts [h, map_one _]

theorem invol (sp : σ.IsReflectionTransition v i ρ) (hp : ↑p ∈ maximalIdeal σ.B) (x) : ρ (ρ x) = x := by
  refine RingHom.congr_fun (σ.stalk.etale.ext (x := ρ.comp ρ) (y := .id _) (maximalIdeal _) (Ideal.le_radical hp) ?_ fun x =>
    sub_add_sub_cancel (ρ (ρ x)) _ _ ▸ add_mem (sp.res (ρ x)) (sp.res x)) x
  change (σ.δ.map ρ).map ρ = σ.δ
  rw [sp.map, ← Pt.map_pull, sp.map, Pt.pull_pull, ArtinAllFieldsProofs.ConjugatedBruhatMaps.perm_perm, Pt.pull_id]

theorem sat_top {R : Type} [CommRing R] [IsNoetherianRing R] {T B : Ideal R} (h : B ≤ CyclicPatchedModules.sat T B) : CyclicPatchedModules.sat T B = ⊤ := by
  have e := WellFoundedGT.iSup_eq_monotonicSequenceLimit ⟨fun m : ℕ => T.colon (B ^ m : Ideal R), fun _ _ l => Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right l)⟩
  obtain ⟨k, h⟩ : ∃ k : ℕ, B ≤ T.colon (B ^ k : Ideal R) := ⟨_, h.trans e.le⟩
  have le : B ^ (k + 1) ≤ T := by rw [pow_succ']; exact Ideal.mul_le.2 fun _ m => Submodule.mem_colon.1 (h m)
  exact (Ideal.eq_top_iff_one _).2 (Submodule.mem_iSup_of_mem (k + 1) (Submodule.mem_colon.2 fun _ m => T.mul_mem_left _ (le m)))

theorem sym (H : IsReal Pa Th) (h : SmoothCrossing.Refl a v i ρ r) (pr : (a.X (n + 2)).IsPrime) (W : a.Word s) :
    a.X (n + 2) ≤ (a.X (n + 2)).comap r ∧ ∀ x, W.Symm x → r x - x ∈ a.X (n + 2) := by
  have hd : head S (n + 2) (n + 2) = .id _ := ContinuousMonoidHom.ext fun t => funext fun l => dif_pos l.2
  have eb : a.bdry (n + 2) = (bdryAll S O _).map (σ.δ.map a.f) := by rw [At.bdry, hd, Pt.pull_id]
  obtain ⟨b, mem, off⟩ : ∃ b ∈ bdryAll S O (n + 2), σ.δ.map a.f b * r (σ.δ.map a.f b) ∉ a.X (n + 2) := by
    by_contra! k
    have := (Ideal.subset_union (I := bdryAll S O (n + 2)) (J := (a.X (n + 2)).comap (σ.δ.map a.f)) (K := (a.X (n + 2)).comap ((σ.δ.map a.f).map r))).1
      fun b m => pr.mem_or_mem (k b m)
    rw [← Ideal.map_le_iff_le_comap, ← Ideal.map_le_iff_le_comap, SmoothCrossing.ReflectedModules.map_eq h, SmoothCrossing.ReflectedModules.bdry_perm, or_self, ← eb] at this
    exact pr.ne_top (sat_top this)
  have hb (I) (f : S.IsFamily I) : b ∈ S.famIdeal O I :=
    Ideal.le_of_dvd (show S.famIdeal O I ∣ bdryAll S O _ from Finset.dvd_prod_of_mem _ (by simpa using f)) mem
  have can {k : ℕ} {x} (m : (σ.δ.map a.f b * r (σ.δ.map a.f b)) ^ k * x ∈ a.X (n + 2)) := (pr.mem_or_mem m).resolve_left (mt (pr.mem_of_pow_mem k) off)
  have st : a.X (n + 2) ≤ (a.X (n + 2)).comap r := iSup_le fun l x m => by
    obtain ⟨k, hk⟩ := SmoothCrossing.ReflectedModules.swap (e := fun _ => true) h H (by omega) le_rfl (𝒮 := .univ) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) fun I f _ => hb I f
    rw [hd, Pt.pull_id] at hk
    have := can (T₀_le a _ (hk _ (Submodule.mem_colon.1 m _ (Ideal.pow_mem_pow (eb.ge (Ideal.mem_map_of_mem _ mem)) l))))
    rw [smul_eq_mul, map_mul, map_pow] at this
    exact (pr.mem_or_mem this).resolve_right fun m => off (Ideal.mul_mem_left _ _ (pr.mem_of_pow_mem l m))
  obtain ⟨k, -, hk⟩ := H.imports.swap σ.large.toFull (δ := .id _) (e := fun _ => true) (𝒮 := .univ) (v := v) (π := .swap i j.succ) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun I f _ => hb I f) (τ := S.perm v (.swap i j.succ)) (fun x => congr($(ArtinAllFieldsProofs.ConjugatedBruhatMaps.perm_perm v i j.succ) x))
    (fun k l hl => ⟨W.here.letter k l hl, funext fun g => by
      obtain ⟨x, e⟩ := (AlgHom.mem_range _).1 (W.through k l hl g)
      rw [Function.comp_apply, ← e, push_push]
      exact congrArg (push O · x) (ContinuousMonoidHom.ext fun t => perm_fix _ (t := torMap _ c t) fun _ => h.av _)⟩) h.pt h.invol rfl h.deep rfl W.defines
  rw [SmoothCrossing.base_pt, Pt.pull_id] at hk
  exact ⟨st, fun x sy => sy v i j.succ r h.pt (fun x => Ideal.map_le_iff_le_comap.2 (h.coll.trans a.centre.ge) (h.congr x)) _
    (sup_le le_rfl (Ideal.map_le_iff_le_comap.2 st)) fun f m => can (T_le a _ (hk f m))⟩

theorem dom {A : Type} [CommRing A] (h : IsRegularLocalRing A) : IsDomain A := by
  have := (show IsCoord (Empty.elim : _ → A) from ⟨h, by simp, by simp⟩).isFrame.prime
  rw [EisensteinContinuation₃.ideal, Set.range_eq_empty, Ideal.span_empty] at this
  exact .of_bot_isPrime A

theorem seed_dom (P : Th.ComplexesTheorems) (s : σ.Seed) : IsDomain s.X := by
  choose a _ ha using s.sheet.on.near.seed.exists_isT σ.large
  exact dom (Sh.seed_frame P s (ha _) (Fintype.equivFin _).symm (fun _ => ha _) rfl).2.2.1

theorem main (H : IsReal Pa Th) (h : SmoothCrossing.Refl a v i ρ r) (sm : a.Smooth s) (cr : σ.Crossing v i 𝔤 Y)
    (co : ∀ b, σ.eis.dL b ∉ 𝔤 → IsCoord (Ideal.Quotient.mk (a.X (j + 2)) ∘ a.f ∘ ![(p : σ.B), σ.u j.succ b, ρ (σ.u j.succ b)]))
    (more : (j ≠ Fin.last n → (a.X (n + 2) ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map (σ.δ.map a.f)).IsPrime) ∧
      ∀ y, σ.π y = Y → (σ.coll v i).map a.f ≤ a.X (n + 2) ⊔ a.𝔧 ⊔ Ideal.span {a.f y})
    (here : ∀ (𝔞 : Ideal σ.B) (m : ℕ) b, a.f b ∈ a.X (n + 2) ⊔ a.𝔧 ^ m ⊔ 𝔞.map a.f → ∃ d ∉ 𝔤.comap σ.π, ∃ y ∈ 𝔞, s.φ (d * b - y) ∈ s.𝔪 ^ m)
    (there : ∀ (𝔞 : Ideal σ.B) (m : ℕ) b, s.φ b ∈ s.𝔪 ^ m ⊔ 𝔞.map s.φ → ∃ d, s.φ d ∉ s.𝔪 ∧ ∃ y ∈ 𝔞, s.φ (d * b - y) ∈ s.𝔪 ^ m)
    (x : S.U₀) (av : S.proj v x = 1) (h₁ : j ≠ Fin.last n → S.zetaDifferential (S.kummerClass x) ∉ S.ratios σ.δ.centre (Fin.last n).castSucc (Fin.last _))
    (h₂ : j = Fin.last n → ∃ c ∉ 𝔤, ∃ c' ∉ 𝔤, c * σ.eis.dL x - c' * Y ∈ Ideal.span {(p : σ.Λ), σ.eis.L}) (m : ℕ) (f₀)
    (adm : s.φ (σ.u (Fin.last _) x) ^ m * f₀ ∈ s.Adm) :
    RegAt (s.φ.comp (ρ.eqLocus (.id _)).subtype) s.𝔪 (𝔤.comap (σ.π.comp (ρ.eqLocus (.id _)).subtype)) f₀ := fun k => by
  have := (sm.regular _ (by omega) le_rfl).1
  have := dom this
  have := dom sm.eis_regular
  have := seed_dom H.partI s
  have := isSheet_noetherian H.partI σ.large s.sheet
  let q := Ideal.Quotient.mk (a.X (n + 2))
  have : IsLocalHom q := .of_surjective q Ideal.Quotient.mk_surjective
  have mem (I : Ideal a.R) (y) : q y ∈ I.map q ↔ y ∈ a.X (n + 2) ⊔ I := by rw [sup_comm]; exact Ideal.mem_quotient_iff_mem_sup
  have ms (I : Ideal a.R) : (a.X (n + 2) ⊔ I).map q = I.map q := by rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]
  have pr {I : Ideal a.R} (_ : (a.X (n + 2) ⊔ I).IsPrime) : (I.map q).IsPrime :=
    ms I ▸ Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans_le le_sup_left)
  have un (d) : IsUnit (q.comp a.f d) ↔ σ.π d ∉ 𝔤 := by rw [cen a, notMem_maximalIdeal]; exact isUnit_map_iff q _
  have sa : Same (q.comp a.f) s.φ (a.𝔧.map q) s.𝔪 := ⟨pr ((Ideal.Quotient.isDomain_iff_prime _).1 inferInstance),
    fun m b => by rw [← Ideal.map_pow, RingHom.comp_apply, mem]; exact At.mem_iff H sm m b,
    fun 𝔞 m b k => (here 𝔞 m b (by rwa [sup_assoc, ← mem, Ideal.map_sup, Ideal.map_pow, Ideal.map_map a.f])).imp fun d => And.imp_left (un d).2, there⟩
  obtain ⟨W⟩ := a.exists_word s H
  obtain ⟨y, ct, sy⟩ := W.adm H sm adm
  obtain ⟨st, fx⟩ := sym H h ((Ideal.Quotient.isDomain_iff_prime _).1 inferInstance) W
  obtain ⟨τ, comm, fy⟩ : ∃ τ : _ →+* _, (∀ b, τ (q.comp a.f b) = q.comp a.f (ρ b)) ∧ τ (q y) = q y :=
    ⟨Ideal.quotientMap _ r st, fun b => congrArg q (h.comm b), Ideal.Quotient.eq.2 (fx y sy)⟩
  rw [← map_pow] at ct
  have g : Goes (q.comp a.f) s.φ (a.𝔧.map q) s.𝔪 (s.φ (σ.u (Fin.last _) x ^ m) * f₀) (q y) := fun m =>
    let ⟨d, u, b, x, y⟩ := ct m; ⟨d, (un d).2 u, b, x, by rw [← Ideal.map_pow]; exact (mem _ _).2 y⟩
  have iu (b : S.U₀) : a.f (σ.u (Fin.last _) b) ∈ (S.GlobalCharacterIdeal O (Fin.last _)).map (σ.δ.map a.f) := by
    rw [map_parameterIdeal_eq_span_range, Spot.u, map_sub, map_one]; exact Ideal.subset_span ⟨⟨b.1, b.2.1⟩, rfl⟩
  have ij (b) := Ideal.mem_map_of_mem q (((eis_le a (K := a.𝔧)).1 le_rfl).2 (Fin.last _) j.2 (iu b))
  have fu := (comm _).trans (congrArg _ (fix_u h.sp av (Fin.last _)))
  obtain ⟨ne, z, e⟩ : q.comp a.f (σ.u (Fin.last _) x) ≠ 0 ∧ q.comp a.f (σ.u (Fin.last _) x) ^ m ∣ q y := by
    by_cases ej : j = Fin.last n
    · obtain ⟨w, rfl⟩ := σ.onto Y
      obtain ⟨b, hb⟩ := cr.dL
      obtain ⟨γ, e, gen⟩ := first H sm (congrArg Fin.val ej) cr hb (h₂ ej)
      have co := co b hb
      rw [show j.1 + 2 = n + 2 by simp [ej]] at co
      rw [show j.succ = Fin.last _ by simp [ej]] at co e gen
      have co : IsCoord ![q p, q.comp a.f (σ.u (Fin.last _) b), τ (q.comp a.f (σ.u (Fin.last _) b))] := by
        rw [comm, ← map_natCast a.f]; convert co; ext l; fin_cases l <;> rfl
      have e : q.comp a.f (σ.u (Fin.last _) x) = q.comp a.f (σ.u (Fin.last _) b) * q γ := Ideal.Quotient.eq.2 e
      rw [e] at fu ⊢
      refine cross τ co fu ?_ fy (sa.dvd (coord_prime co 1) (ij b) ⟨_, e⟩ g)
      let K := (Ideal.span {q p, q.comp a.f (σ.u (Fin.last _) b), q γ}).comap q
      have t : a.f (σ.u (Fin.last _) b) ∈ K := Ideal.subset_span (.inr (.inl rfl))
      have := (Submodule.sub_mem_iff_left K t).1 (gen K (Ideal.mk_ker.ge.trans (Ideal.comap_mono bot_le)) (Ideal.subset_span (.inl rfl)) t
        (Ideal.subset_span (.inr (.inr rfl))) (more.2 w rfl (h.congr _)))
      rw [h.comm] at this; rwa [comm]
    have le := map_IU_last_le_X_sup_span H sm (Fin.lt_last_iff_ne_last.2 ej) ⟨x.1, x.2.1⟩ (h₁ ej)
    have ne : q.comp a.f (σ.u (Fin.last _) x) ≠ 0 := fun z =>
      sm.off _ j.le_last (le.trans (sup_le le_rfl ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.Quotient.eq_zero_iff_mem.1 z))))
    have := pr (more.1 ej)
    rw [le_antisymm ((Ideal.map_mono le).trans (ms _).le) (Ideal.map_mono ((Ideal.span_singleton_le_iff_mem _).2 (iu x))), Ideal.map_span, Set.image_singleton] at this
    exact ⟨ne, sa.dvd ((Ideal.span_singleton_prime ne).1 this) (ij x) dvd_rfl g⟩
  rw [e, map_mul, map_pow, fu] at fy
  rw [e, ← map_pow] at g
  have two : IsUnit (2 : a.R) := notMem_maximalIdeal.1 fun t => by
    obtain ⟨l, e⟩ := Nat.Prime.odd_of_ne_two Fact.out F.odd
    exact comb (z := 1) (le_max sm).2 t 1 (-l) (by rw [congrArg (Nat.cast (R := a.R)) e]; push_cast; ring) isUnit_one
  rw [At.𝔧, Pt.map, ← Ideal.map_map σ.δ a.f, Ideal.map_map a.f] at sa g
  obtain ⟨d, b, fd, fb, u, e⟩ := sa.average (sa.div (by rw [map_pow]; exact pow_ne_zero m ne) g) (invol h.sp fun u => (le_max sm).2 (by simpa using u.map a.f)) τ comm
    (mul_left_cancel₀ (pow_ne_zero m ne) fy) (two.map q) k
  exact ⟨⟨d, fd⟩, (un d).1 u, ⟨b, fb⟩, e⟩

end ArtinAllFields.CyclicPatchedModules.DeepPrimes₂
