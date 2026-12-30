import Gln.ArtinConjecture.AllFields.PatchedComplexes.SuccessiveStalks.RankStep
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.Coordinates
import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Ends
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.MinimalPresentations
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.SpecialPointModules.AgreementOffBoundary
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.SuccessiveStalks
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n m N k : ℕ} {O A B R : Type} [CommRing O] [IsCoef p O] [CommRing A] [CommRing B] [CommRing R]
  {Pa : Patched E O} {Th : Theory E O} {j l : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H} {e : ℕ → Bool}

theorem regular_head {x : Pt O (S.Tor N) R} {K : Ideal R} (h : S.IsRegularPt (K.comap x)) (hi : m ≤ N) : S.IsRegularPt (K.comap (x.pull (head S m N))) := by
  induction hi using Nat.decreasingInduction with
  | self => rwa [Sh.head_self]
  | of_succ k _ ih => rw [← Sh.head_trunc]; exact ih.trunc

theorem regular_𝔢 (P : Th.ComplexesTheorems) (s : σ.Seed) : S.IsRegularPt ((s.𝔢.comap σ.π).comap σ.δ) := by
  have := FFinite.of_completeNoetherianLocal p σ.B
  obtain ⟨R, _, _, f, g, ch, -, -, e, su, ker⟩ := isSheet_chart P σ.large σ.stalk.flat σ.stalk.etale s.sheet
  obtain ⟨𝔱, le, ht⟩ := BaseChange₃.exists_general ch.near.seed
  refine fun I hI k => BaseChange₃.general_regular σ.large ht I hI (k.trans fun b m => ?_)
  rw [← Sheet.comap_map_of_flat ch.flat ht.1.prime (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (Ideal.map_le_of_le_comap le))]
  refine (Ideal.comap_map_of_surjective g su _).le.trans (sup_le le_rfl (ker.le.trans ((P.upTo σ.large).sheet_le_seed ch.near ht.1 le))) (?_ : (g.comp f) (σ.δ b) ∈ (𝔱.map (σ.δ.map f)).map g)
  rw [Sheet.map_pt, Ideal.map_map f, e]
  have iu (i) := (IU_le_eis_ideal i).trans ht.1.eis_le
  refine (Ideal.comap_map_of_surjective s.ρ s.onto _).le.trans (sup_le le_rfl (s.ker.le.trans (Ideal.map_mono (sup_le (Ideal.map_mono (iu _)) (Ideal.map_mono (iSup₂_le fun i _ => iu i)))))) ?_
  rw [Ideal.mem_comap, s.comm]
  refine Ideal.mem_of_dvd _ (Ideal.mem_span_singleton.1 m) ?_
  simpa only [map_natCast] using Ideal.mem_map_of_mem s.ρ (Ideal.mem_map_of_mem s.φ (Ideal.mem_map_of_mem σ.δ (ht.1.eis_le p_mem_eis)))

theorem sat_eq {I K 𝔟 𝔠 X : Ideal R} (h : Common.IsSheet I K 𝔟 X) (le : 𝔠 ≤ 𝔟) (off : ¬ 𝔠 ≤ X) : sat I 𝔠 = X := by
  obtain ⟨b, m, n⟩ := SetLike.not_le_iff_exists.1 off
  have pr := Common.isPrime_of_regular h.regular
  refine le_antisymm (iSup_le fun k x hx => (pr.mem_or_mem (h.le (Submodule.mem_colon.1 hx _ (Ideal.pow_mem_pow m k)))).resolve_right fun m => n (pr.mem_of_pow_mem _ m)) fun x hx => ?_
  obtain ⟨k, hk⟩ := h.mem_iff.1 hx
  exact Ideal.mem_iSup_of_mem k (Submodule.mem_colon.2 fun b hb => by rw [smul_eq_mul, mul_comm]; exact hk b (Ideal.pow_right_mono le k hb))

theorem J_le {K : Ideal σ.Λ} : σ.eis.J ≤ K ↔ (p : σ.Λ) ∈ K ∧ σ.eis.L ∈ K ∧ σ.eis.L' ∈ K := by
  simp only [Eis.J, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, σ.p_eq]

variable (H : IsReal Pa Th) (a : At Pa σ 𝔤 c)

abbrev cb (m : ℕ) := (S.bdry O m).map ((σ.δ.map a.f).pull (head S m _))
abbrev Inv (m : ℕ) (X : Ideal a.R) := Common.IsSheet (a.T₀ (fun _ => true) m) (⨆ e, a.T₀ e m) (cb a m) X

theorem bd (P : Ideal a.R) (pr : P.IsPrime) (ce : ∀ u ∈ S.U, a.f (σ.δ.chr (head S (l + 2) _ fun _ => u)) - 1 ∈ P) (le : cb a (l + 2) ≤ P) : (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) ≤ P ∨ cb a (l + 1) ≤ P := by
  have e {N} (I : Ideal (S.𝔸 O N)) (x : Pt O (S.Tor N) a.R) : I ≤ RingHom.ker (x.map (Ideal.Quotient.mk P)) ↔ I.map x ≤ P := by
    rw [Pt.map, ← RingHom.comap_ker, Ideal.mk_ker, Ideal.map_le_iff_le_comap]
  rw [cb, ← Sh.head_trunc, or_iff_not_imp_left]
  refine fun n => (e _ _).1 (Common.bdry_trunc (x := ((σ.δ.map a.f).pull (head S (l + 2) _)).map (Ideal.Quotient.mk P)) (fun u m => ?_) ?_ ((e _ _).2 le))
  · rw [Units.ext_iff, Pt.coe_chr_map, Units.val_one, Ideal.Quotient.mk_eq_one_iff_sub_mem, Pt.chr_pull]; exact ce u m
  · rw [e, Sh.map_IU_pull_eq_castLE _ (by omega)]; exact n

include H

theorem agree (lo : j.1 + 1 ≤ m + 1) (hi : m + 1 ≤ n + 2) (e') : ∃ k : ℕ, cb a (m + 1) ^ k * (⨆ e, a.T₀ e (m + 1)) ≤ a.T₀ e' (m + 1) := Common.agree_iSup fun e => by
  have g := (SmoothCrossing.good_head H a · lo hi)
  obtain ⟨w, hw, hw', -⟩ := (g e).exists_word H.imports (g e') a.sec
  obtain ⟨v, D⟩ := (g e).defines H.imports hw
  obtain ⟨v', D'⟩ := (g e').defines H.imports hw'
  suffices cb a (m + 1) ≤ ((a.T e' (m + 1)).colon (a.T e (m + 1) : Set a.R)).radical from (Ideal.exists_pow_le_of_le_radical_of_fg this (IsNoetherian.noetherian _)).imp fun k hk => by
    rw [At.T₀, Ideal.mul_sup]; exact sup_le_sup (Ideal.mul_le.2 fun r hr => Submodule.mem_colon.1 (hk hr)) (Ideal.mul_le_inf.trans inf_le_right)
  rw [cb, ← SmoothCrossing.base_pt]
  refine Ideal.map_le_of_le_comap fun b hb => ?_
  obtain ⟨k, hk⟩ := ArtinAllFieldsProofs.SheetModuleAgreement.agree_off H.imports σ.large.toFull hw.letter D D' fun J h k => CyclicPatchedModules.Sd.bdry_le h k hb
  exact ⟨k, Submodule.mem_colon.2 hk⟩

theorem low : Inv a (j + 1) (a.X (j + 1)) := by
  have ne := Sh.spot_near σ
  have hp := Common.p_mem ne.seed
  obtain ⟨A, _, _, _, y, ι, st, loc, su, eq, -⟩ := MovedPoints.lowStalk (S := S) hp (movedPointPullback a.y (head S (j + 1) _))
  replace eq : σ.δ.pull (head S (j + 1) _) = (base y).map ι := by rw [← a.base_eq]; exact congrArg base eq.symm
  generalize base y = y at st eq
  obtain ⟨V, sm, hV⟩ := ArtinAllFields.CyclicPatchedModules.SmoothCrossing.SmoothStalk.smooth_head (by omega) hp σ.stalk.etale st.etale eq su (Ideal.map_le_of_le_comap (Sh.tors_le_prime (Ideal.comap_isPrime _ _) σ.eis_le))
  rw [eq] at ne
  have hy : S.IsStalkPt y := ⟨y.centre_map ι ▸ ne.seed, st, closed ι su⟩
  have ny := Common.near hy
  have P := H.imports.partI.atLevel σ.large j
  have Q := H.partI.atLevel σ.large j
  obtain ⟨X, sh⟩ := Common.exists_sh H.imports.partI σ.large hy
  have T : Th.T y = Pa.toEnds.hat Pa.toEnds.e₀ y := AdicCompletionLimits.ideal_eq_of_artinian_localHom fun C _ _ _ q _ => by
    rw [Common.map_hat_artinian P ny, ← Q.T_map y q ny (Common.near_map ny q), H.gives.T_eq σ.large _ (Common.nil_map ny q)]
  have eX : X = Th.sheet y := sh.eq fun r => by rw [Q.mem_sheet y ny st.flat, T]; rfl
  have k (I : Ideal A) : (I.map ι ⊔ (tors O _).map σ.δ).map a.f = V.map a.f ⊔ (I ⊔ (tors O _).map y).map (a.f.comp ι) := by
    rw [← hV, sup_left_comm, ← Ideal.map_sup, Ideal.map_sup a.f, Ideal.map_map]
  have e₁ : a.X (j + 1) = V.map a.f ⊔ X.map (a.f.comp ι) := by rw [a.X_low H, eq, Q.sheet_map y ι ny ne, k, ← eX, sup_of_le_left (le_sup_right.trans sh.le)]
  have e₂ (e) : a.T₀ e (j + 1) = V.map a.f ⊔ (Pa.toEnds.hat₀ e y).map (a.f.comp ι) := by rw [At.T₀, a.T_low H, eq, P.hat_map e ny ne, Sheet.map_pt (tors O _), ← Ideal.map_sup, k]; rfl
  have := sheet_up (flat_comp sm.flat a.stalk.flat) sh (e₁ ▸ (SmoothCrossing.regular_low H a).1)
  rw [Ideal.map_iSup, sup_iSup, Ideal.map_map y] at this
  simp only [Inv, e₁, e₂]
  rw [cb, Pt.map_pull, eq]; exact this

variable (s : σ.Seed) (h : σ.eis.Good 𝔤) (le : s.𝔢 ≤ 𝔤)
include h le

theorem up_𝔢 : SmoothCrossing.up a s.𝔢 = SmoothCrossing.up a σ.eis.J := by
  have site := Spot.Seed.site H.partI s (.inr h) le
  refine le_antisymm (Ideal.map_le_of_le_comap fun b hb => ?_) (SmoothCrossing.up_mono a (J_le.2 (by simp [Spot.Seed.𝔢, site.mapL, site.mapL', Ideal.mem_span_singleton_self])))
  obtain ⟨t, ht, m⟩ := site.generic (σ.π b) (by rw [σ.p_eq]; exact Ideal.mem_span_singleton.1 hb)
  obtain ⟨t, rfl⟩ := σ.onto t
  rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ (notMem_maximalIdeal.1 fun k : a.f t ∈ _ => ht (a.centre.le k)), ← map_mul]
  exact SmoothCrossing.mem_up a (by rwa [map_mul])

theorem X_eq {X} (inv : Inv a m X) (hi : m ≤ n + 2) (hX : X ≤ SmoothCrossing.up a σ.eis.J) : a.X m = X := by
  obtain ⟨w, hw⟩ := E.P_nonempty
  have v : S.primes := ⟨_, S.prime_mem_primes.2 (S.isLevel.pPlaces_subset (E.P_subset hw))⟩
  have pr := (Common.isPrime_of_regular inv.regular).comap ((σ.δ.map a.f).pull (head S m _))
  have pp := (Sh.smooth_prime (s.smooth H.partI)).2
  have reg := regular_𝔢 H.partI s
  rw [← Sheet.comap_map_of_flat a.stalk.flat (P := s.𝔢.comap σ.π) ((((Ideal.span_singleton_prime pp.ne_zero).2 pp).comap s.ψ).comap σ.π)
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (Ideal.map_le_of_le_comap ((Ideal.comap_mono le).trans a.centre.ge)))] at reg
  refine sat_eq inv (Ideal.map_mono (bdryAll_le v)) fun k => ?_
  rw [At.bdry, Ideal.map_le_iff_le_comap, bdryAll_eq v, pr.mul_le, pr.prod_le] at k
  obtain ⟨I, m, k⟩ := k.resolve_left (mt Ideal.map_le_of_le_comap inv.off)
  simp only [Finset.mem_filter] at m
  exact m.2.2 fun u => regular_head (x := σ.δ.map a.f) (K := SmoothCrossing.up a s.𝔢) reg hi I m.2.1 (k.trans (Ideal.comap_mono (hX.trans (up_𝔢 H a s h le).ge))) u v

theorem next (jl : j ≤ l) (inv : Inv a (l + 1) (a.X (l + 1)) ∧ a.X (l + 1) ≤ SmoothCrossing.up a σ.eis.J) {ν : Iwasawa a.R S.LevelClassGroup}
    (ru : ∀ b, IsRankStep S (fun x => a.f (σ.δ.chr (S.emb l.succ x))) b (S.int ν) (a.T (fun _ => true) (l + 1)) (a.T (Function.update (fun _ => true) (l + 1) b) (l + 2)))
    (pair : Common.IsPair (fib a (l + 1)) (S.int ν 1) (S.int ν F.dε)) (mem : Ideal.span {S.int ν 1, S.int ν F.dε} ≤ SmoothCrossing.up a σ.eis.J) :
    (((Inv a (l + 2) (a.X (l + 2)) ∧ a.X (l + 2) ≤ SmoothCrossing.up a σ.eis.J) ∧ (p : a.R) ∉ a.X (l + 2)) ∧ ¬ (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) ≤ a.X (l + 2)) ∧
      a.X (l + 2) ⊔ (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) = a.X (l + 1) ⊔ (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) ⊔ Ideal.span {S.int ν 1, S.int ν F.dε} := by
  have al (m) := le_iSup (a.T₀ · m)
  obtain ⟨X, sh, hp, off, eq, -⟩ := step H a jl rfl inv.1 (fun L => iSup_le fun e => L.desc (al _ e)) ru pair (al _ _) (al _)
    (iSup_le (T_le H a jl le_sup_right fun e => le_sup_of_le_left (al _ e))) (agree H a (by omega) (by omega) _) (bd a)
  have k := le_sup_left.trans (eq.le.trans (sup_le (sup_le inv.2 ((of_ker a (SmoothCrossing.up_mono a bot_le)).2.1 _ (by simpa using jl))) mem))
  rw [X_eq H a s h le sh (by omega) k]
  exact ⟨⟨⟨⟨sh, k⟩, hp⟩, off⟩, eq⟩

theorem smooth_good : a.Smooth s := by
  have kJ : (RingHom.ker σ.π).map a.f ≤ SmoothCrossing.up a σ.eis.J := SmoothCrossing.up_mono a bot_le
  have lo := Sh.low_le.1 σ.ker.ge
  have Xk : a.X (j + 1) ≤ (RingHom.ker σ.π).map a.f := (a.X_low H).le.trans (Ideal.map_mono (sup_le lo.1 lo.2.1))
  have := (Sh.spot_near σ).pComplete
  obtain ⟨μ, u, hμ, -, ru⟩ := a.exists_isRankStep_first_rank H fun _ => true
  obtain ⟨x, y, e₁, e₂, -⟩ := first_moments hμ
  have pair := pair_first a h e₁ e₂
  have eJ : SmoothCrossing.up a σ.eis.J = (RingHom.ker σ.π).map a.f ⊔ .span {a.f (S.int μ 1), a.f (S.int μ F.dε)} ⊔ .span {(p : a.R)} := by
    obtain ⟨d, e₂⟩ := e₂
    have : σ.eis.J = .span (insert (σ.π p) (insert (σ.π (S.int μ 1)) (insert (σ.π (S.int μ F.dε)) ∅))) := eq_of_forall_ge_iff fun K => by
      simp only [J_le, Ideal.span_le, Set.insert_subset_iff, Set.empty_subset, and_true, SetLike.mem_coe, map_natCast]
      exact and_congr_right' (Tri.both ⟨x.1, y.1, d, x.isUnit, y.isUnit, by rw [e₁]; simp, by convert K.zero_mem; linear_combination e₂⟩).symm
    rw [this, SmoothCrossing.up_insert, SmoothCrossing.up_insert, SmoothCrossing.up_insert, Ideal.span_empty, map_natCast, Ideal.span_insert, ← sup_assoc, sup_right_comm (SmoothCrossing.up a ⊥)]; rfl
  rw [map_int μ isFn_one, map_int μ isFn_dε] at pair eJ
  have first := next H a s h le le_rfl ⟨low H a, Xk.trans kJ⟩ ru pair ((le_sup_of_le_left le_sup_right).trans eJ.ge)
  choose ν la rl using fun l => a.exists_isRankStep_subsequent H (fun _ => true) (i := l)
  have lat (l) (lt : j < l) (inv) := next H a s h le lt.le inv (rl l lt) (isPair_fib_of_isLater a lt (la l lt) (T_fib H a lt.le)) <| Sh.pair_le.2 <|
    (tri_int_lk_zeta a (la l lt) (le_sup_left.trans (inv.1.le.trans inv.2)) (eJ.ge (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))) fun i k _ => (of_ker a kJ).2.1 i k).both.2 ((of_ker a kJ).2.2 l lt)
  have all (m) (lo : j.1 ≤ m) (hi : m ≤ n + 1) : (Inv a (m + 1) (a.X (m + 1)) ∧ a.X (m + 1) ≤ SmoothCrossing.up a σ.eis.J) ∧ (p : a.R) ∉ a.X (m + 1) := by
    induction m, lo using Nat.le_induction with
    | base =>
      obtain ⟨_, pp⟩ := Sh.smooth_prime (σ.smooth H.partI)
      refine ⟨⟨low H a, Xk.trans kJ⟩, fun m => pp.ne_zero ?_⟩
      rw [← map_natCast a.f] at m; rw [← map_natCast σ.π]
      exact (Sheet.comap_map_of_flat a.stalk.flat (RingHom.ker_isPrime σ.π) (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (ker_le a))).le (Xk m)
    | succ m lo ih =>
      obtain rfl | lt := lo.eq_or_lt
      exacts [first.1.1, (lat ⟨m, hi⟩ lt (ih (by omega)).1).1.1]
  replace lat := fun l lt => lat l lt (all l lt.le l.2.le).1
  have eis : a.X (n + 2) ⊔ a.𝔧 = SmoothCrossing.up a σ.eis.J := by
    have iu := (of_ker a le_rfl).2.1 j.succ le_rfl
    rw [SmoothCrossing.eis_top H a (by rw [Spot.I, ← Sheet.map_pt, first.2]; exact le_sup_of_le_left le_sup_left) fun l lt => ⟨_, la l lt, (lat l lt).2⟩, eJ, sup_right_comm]
    refine congrArg (· ⊔ _) ?_
    conv_lhs => rw [← sup_of_le_right iu, ← sup_assoc, first.2, sup_right_comm, sup_of_le_right (sup_le Xk iu)]
  refine ⟨fun i lo hi => ?_, fun l k => ?_, fun l lt => ⟨_, la l lt, (lat l lt).2⟩, eis.trans (up_𝔢 H a s h le).symm, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact (all m (by omega) (by omega)).imp_left (·.1.regular)
  · obtain rfl | lt := eq_or_lt_of_le k
    exacts [first.1.2, (lat l lt).1.2]
  have := h.prime
  have := (SmoothCrossing.coord_up a (ArtinAllFields.EisensteinContinuation₃.ConeAux.good_coordAt h (by rw [σ.p_eq]; exact Sh.smooth_at (σ.smooth H.partI) (J_le.1 h.le).1)) {0, 1, 2}).1
  rw [Set.image_insert_eq, Set.image_pair] at this
  rw [eis]; exact this

end ArtinAllFields.CyclicPatchedModules.SuccessiveStalks
