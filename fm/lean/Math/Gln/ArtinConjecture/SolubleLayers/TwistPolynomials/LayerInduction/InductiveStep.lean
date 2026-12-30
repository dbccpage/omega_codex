import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.RankBound
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.TwistedBlocks
noncomputable section
namespace ArtinSoluble.G.LayerInduction
open Matrix Charts Sum
variable {B Δ ι : Type} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι] [CommGroup Δ] [Fintype Δ] [DecidableEq Δ]
  {p : ℕ} [Fact p.Prime] {D : R.Setting p} {C : Ctx D} {L L' : LimitField p} {v : ι → Place p} {c : ι → ι}

theorem good_of_mem (hL : IsFld D L) {u x : Place p} (h : D.Good u) : x ∈ u.prime L → D.Good x := by
  rintro ⟨g, hg, rfl⟩; rwa [D.good_smul (D.K_galois.le (hL.reached.le_K hg))]

theorem ample_up (Q : Gal D L L' Δ) (am : C.Ample L) (hv : Lines D L v c) (sp : ∀ i, (v i).Split D.K L')
    (en : enough (Fintype.card Δ * rk D L) ≤ Fintype.card {i // c i = i}) :
    ∃ c' χ, Lines D L' (Q.up v) c' ∧ C.Nice L' χ (Q.up v) ∧ Full c' (rk D L') (C.P L' C.red χ (Q.up v)).uncurry := by
  have fL := Q.step.lower
  obtain ⟨k, hk⟩ := even_rk fL.reached.le_K
  obtain ⟨y, ly, hy⟩ := exists_free Q.lay' ((Set.finite_range v).image _) (Fin k)
  obtain ⟨B, _, _, w, cB, j, W, X, ej, inj, hj, jW, gd, mn, -⟩ := exists_main Q am (hv.sum (ly L fL Q.step.galois.le) fun i => (hy i).2.1)
    (Sum.forall.2 ⟨sp, fun i => (hy i).2.2.1⟩) (en.trans (Fintype.card_le_of_injective _ (Subtype.map_injective (by simp) inl_injective)))
  let f : ι × Δ → B × Δ := Prod.map (j ∘ inl) id
  let g : (Fin k ⊕ Fin k) × Δ → B × Δ := Prod.map (j ∘ inr) id
  have hf : Function.Injective f := (inj.comp inl_injective).prodMap Function.injective_id
  have ic := X.cover.inv
  obtain ⟨cf, hcf⟩ : ∃ cf : _ → _, ∀ a, X.c (f a) = f (cf a) := ⟨fun a => (c a.1, (X.c (f a)).2), fun a => Prod.ext ((X.cover.comm _).trans (hj _)) rfl⟩
  obtain ⟨cg, hcg⟩ : ∃ cg : _ → _, ∀ a, X.c (g a) = g (cg a) := ⟨fun a => (a.1.swap, (X.c (g a)).2), fun a => Prod.ext ((X.cover.comm _).trans (hj _)) rfl⟩
  have good : ∀ i ∉ Set.range (inl ∘ f), D.Good (Sum.elim (Q.up w) X.z i) := by
    rintro (⟨q, d⟩ | z) h
    · refine good_of_mem (u := w q) fL ?_ ⟨_, (Q.γ d).2, rfl⟩
      obtain ⟨i | i, rfl⟩ | h := gd q
      exacts [(h ⟨(i, d), rfl⟩).elim, (congrArg D.Good (congrFun ej (inr i))).mpr (hy i).1, h]
    · exact (X.hz z).1
  obtain ⟨ψ, ps, an, gψ, -, s, -⟩ := X.nice'.toPasses.unfold True Q.step.upper X.lines' (f := inl ∘ f)
    (fun i h => ⟨mt (X.lines'.inert_iff i).2 (not_inert Q.step.upper.reached.le_K (.inr (good i h))), fun ⟨a, e⟩ =>
      h ⟨cf a, by rw [← X.lines'.invol Q.step.upper i, ← e]; simp [hcf]⟩⟩) (fun _ => X.nice'.anti) (Set.finite_empty.image _)
  have l := X.lw'.comp hf fun a => (hcf a).symm
  rw [show Q.up v = Sum.elim (Q.up w) X.z ∘ inl ∘ f from funext fun a => congrArg ((Q.γ a.2).1 • ·) (congrFun ej (inl a.1)).symm, Q.rk]
  refine ⟨cf, ψ, l, ⟨ps, gψ X.nice'.good good, an trivial⟩, fun H hH => ?_⟩
  have icf := l.invol Q.step.upper
  have low := X.indepκ.rank (inj.comp inr_injective) (by simp [hk])
  have sD := skew_diff X.situation_map_red.skew
  have al := mn.all
  have up := mn.rank (Sum.elim f g) (X.c ∘ Sum.elim f g) (by simp [f, g, jW]) (by simp [f, g, jW, X.cover.comm, hj])
  generalize diff (free fun e => (X.M e).map C.red) = M at *
  rw [show M.submatrix g g = (M.submatrix (Sum.elim f g) (X.c ∘ Sum.elim f g)).toBlocks₂₂.submatrix id cg from
    Matrix.ext fun a b => congrArg (M (g a)) (ic.eq_iff.1 (hcg b))] at low
  obtain ⟨U, hU⟩ := exists_gram_eq (two_ne C) (M := M.submatrix (Sum.elim f g) (X.c ∘ Sum.elim f g)) (fun a b => by simpa [ic _] using sD (Sum.elim f g a) (X.c (Sum.elim f g b))) up
    (low.trans (rank_submatrix_le _ _ _))
    (N := (diff H).submatrix id cf) (fun a b => by simpa [icf _] using skew_diff hH.skew a (cf b)) ((rank_submatrix_le _ _ _).trans hH.rank)
  obtain ⟨D', al, hD'⟩ := (isLim_limit _ _ _).gram ic al (g := g) hf (by rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> exact jW _) (fun a => ⟨_, (hcg a).symm⟩)
    (by simp [Prod.ext_iff, X.cover.comm, g, hj, inj.eq_iff]) (by simp [f, g, inj.eq_iff]) U
  obtain ⟨H, hH', rfl⟩ := extend_pair icf ic hf hcf hH
  rw [P_eq_principalMinor_map _ X.hM] at s
  have := limit_spec (H := H) (two_ne C) s id hf (by simp) ((isLim_limit _ _ _).congr (al _ (hH'.skew true)) (by
    rintro e _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have := congrFun₂ (hD'.trans hU) a (cf b)
    simp only [submatrix_apply, Function.comp, hcf, icf _] at this
    cases e <;> simp [this, diff]))
  unfold part at this
  simp only [Finset.image_id] at this
  exact this

structure CoefficientDatum (p : ℕ) where
  L : LimitField p
  ι : Type
  [f : Fintype ι]
  [d : DecidableEq ι]
  w : ι → Place p
  e : Bool
  J : Finset ι

attribute [local instance] CoefficientDatum.f CoefficientDatum.d

theorem mem_primes {x : Place p} {K : Subgroup (𝔾 p)} : x ∈ primesOf K (Set.range v) ↔ ∃ i, x ∈ (v i).prime K := Set.exists_range_iff
theorem self_primes {K : Subgroup (𝔾 p)} (i) : v i ∈ primesOf K (Set.range v) := mem_primes.2 ⟨i, Place.mem_prime_self _ _⟩
theorem up_primes (Q : Gal D L L' Δ) (a) : Q.up v a ∈ primesOf L (Set.range v) := mem_primes.2 ⟨a.1, _, (Q.γ _).2, rfl⟩

theorem Mats.unfold {Q : Gal D L L' Δ} {w : B → Place p} {cB} (X : Mats C Q w cB) : ∃ ψ, C.IsTwist L ψ ∧ C.IsGood L ψ ∧ C.Anti L ψ ∧
    C.Dominates L (primesOf L (Set.range w)) ψ X.χ ∧ ∀ H, SkewPair cB (rk D L) H →
      Spec (Sum.elim (C.P L' C.inc ψ (Q.up w)).uncurry (C.P L C.inc ψ w).uncurry)
        (Sum.elim (polys (subst (free fun e => (X.g e).map C.inc) H (free fun e => (X.M e).map C.inc))) (polys H)) := by
  have fL := Q.step.lower
  have le : L' ≤ L := Q.step.galois.le
  have dj : ∀ x ∈ primesOf L (Set.range w), x ∉ primesOf L (Set.range X.z) := by
    simp only [mem_primes]; exact fun x ⟨i, h⟩ ⟨y, h'⟩ => inl_ne_inr (idx_eq (i := inl i) (j := inr y) X.lines.distinct h h')
  have gd : ∀ x ∈ primesOf L (Set.range X.z), D.Good x := fun x h => (mem_primes.1 h).elim fun y => good_of_mem fL (X.hz y).1
  obtain ⟨ψ, tw, un, an, gψ, -⟩ := Ctx.exists_unfolds True fL (X.lw.cSet fL) (X.lz.cSet fL) (Set.disjoint_left.2 dj)
    (fun x h => not_inert fL.reached.le_K (.inr (gd x h))) X.nice.twist X.nice.reg (by
      rintro _ (⟨_, ⟨i, rfl⟩, g, hg, rfl⟩ | ⟨_, ⟨i, rfl⟩, g, hg, rfl⟩) <;> refine Ctx.Through.smul ?_ fL.reached.le_K X.nice.reg.isChar' hg
      exacts [X.nice.through (inl i), X.nice.through (inr i)]) (fun _ => X.nice.anti) (Set.finite_empty.image _)
  refine ⟨ψ, tw, gψ X.nice.good gd, an trivial, un.dominates, fun H hH => ?_⟩
  refine (X.situation_map_inc.cl (by simp) hH).spec (fun y => Sum.elim (polys (subst _ (pairOfEntryList y) _)) (polys (pairOfEntryList y)))
    (Sum.forall.2 ⟨fun x => (reg_subst _ _ _ x.1).pminor x.2, fun x => HasRegularEntries.pminor (M := fun y => pairOfEntryList y x.1) (fun _ _ => reg_apply _) x.2⟩) ?_
  rintro y ⟨t, ht, h⟩
  choose g' g1 g2 using fun e => (h e).1
  choose G' G1 G2 using fun e => (h e).2
  have : ∀ x, ∃ s : C.Ω, (x ∉ primesOf L (Set.range X.z) → s = 0) ∧ ∀ y, x ∈ (X.z y).prime L → s = t y := fun x => by
    rw [mem_primes]
    by_cases h : ∃ y, x ∈ (X.z y).prime L
    exacts [h.elim fun y hy => ⟨t y, fun n => (n h).elim, fun _ h' => congrArg t (idx_eq X.lz.distinct hy h')⟩, ⟨0, fun _ => rfl, fun y hy => (h ⟨y, hy⟩).elim⟩]
  choose T T0 T1 using this
  have sT : Slopes D L True (primesOf L (Set.range X.z)) T := by
    refine ⟨T0, fun g hg x => ?_, fun _ x => ?_⟩ <;> by_cases h : x ∈ primesOf L (Set.range X.z)
    · obtain ⟨y, hy⟩ := mem_primes.1 h
      rw [T1 x y hy, T1 _ y (mem_iff.1 hy ▸ ⟨g, hg, rfl⟩)]
    · rw [T0 x h, T0 _ fun h' => h (by simpa using (X.lz.cSet fL).stable g⁻¹ (L.inv_mem hg) _ h')]
    · obtain ⟨y, hy⟩ := mem_primes.1 h
      rw [T1 x y hy, T1 _ _ (conj_idx X.lz fL hy), ht]
    · rw [T0 x h, T0 _ fun h' => h (by
        simpa [sq, mul_smul] using (X.lz.cSet fL).stable _ (L.inv_mem (fL.reached.N_le D.c_sq)) _ ((X.lz.cSet fL).cStable _ h')), neg_zero]
  have hub : ∀ x ∈ primesOf L (Set.range X.z), x.I ≤ L' ∧ ∃ y, x ∈ (X.z y).prime L' := by
    rintro _ ⟨_, ⟨y, rfl⟩, g, hg, rfl⟩
    refine ⟨fun x hx => by simpa [mul_assoc] using Q.step.galois.conj_mem g hg _ (X.lines'.unram (inr y) (Place.mem_I_smul.1 hx)), ?_⟩
    obtain ⟨x, hx, d, hd, -, rfl⟩ := Q.hub (X.hz y).2.2.2 hg
    exact ⟨y, x, hx, by simp [mul_smul, Place.mem_D.1 hd]⟩
  have e1 : (fun i => T (Sum.elim (Q.up w) X.z i) / deg L L' (Sum.elim (Q.up w) X.z i)) = Sum.elim (0 : B × Δ → C.Ω) fun z => t z / Fintype.card Δ := by
    ext (a | y); exacts [by simp [T0 _ (dj _ (up_primes Q a))], by simp [T1 _ y (Place.mem_prime_self _ _), X.hz, Q.card]]
  have e2 : (fun i => T (Sum.elim w X.z i) / deg L L (Sum.elim w X.z i)) = Sum.elim (0 : B → C.Ω) t := by
    ext (a | y); exacts [by simp [T0 _ (dj _ (self_primes a))], by simp [T1 _ y (Place.mem_prime_self _ _), deg, Subgroup.relIndex_eq_one.2 inf_le_right]]
  have G3 := fun e => (G1 e).poly
  have g3 := fun e => (g1 e).poly
  simp only [← e1, ← P_eq C.inc (X.hM _)] at G3
  simp only [← e2, ← P_eq C.inc (X.hg _)] at g3
  let I : Bool × Finset (B × Δ) ⊕ Bool × Finset B → CoefficientDatum p :=
    Sum.elim (fun x => ⟨L', _, Sum.elim (Q.up w) X.z, x.1, x.2.image inl⟩) fun x => ⟨L, _, Sum.elim w X.z, x.1, x.2.image inl⟩
  refine (congrArg₂ Spec (funext ?_) (funext ?_)).mp (un.spec T sT _ (fun s => (I s).L) (fun _ => 1) (fun s => (I s).e) (fun s => (I s).ι) (fun s => (I s).w) (fun s => (I s).J) ?_ ?_ ?_)
  all_goals try simp only [mul_one]
  all_goals rintro (⟨e, J⟩ | ⟨e, J⟩)
  · exact (congrFun (Ctx.P_comp (w := Sum.elim (Q.up w) X.z) C.inc inl e) J).symm
  · exact (congrFun (Ctx.P_comp (w := Sum.elim w X.z) C.inc inl e) J).symm
  · exact (congrFun (G3 e).2 _).trans ((congrFun (part_pminor_eq_pminor_submatrix inl_injective _) J).trans (congrArg (pminor · J) (G2 e)))
  · exact (congrFun (g3 e).2 _).trans ((congrFun (part_pminor_eq_pminor_submatrix inl_injective _) J).trans (congrArg (pminor · J) (g2 e)))
  · exact ⟨le, Ctx.isFin_one Q.step.upper.reached.le_K, by rw [mul_one]; exact X.isArtinSituation.reg, fun x h => ⟨(hub x h).1, fun _ _ _ => rfl⟩, X.lines'.distinct,
      Sum.forall.2 ⟨fun a => .inl (up_primes Q a), fun y => .inr (self_primes y)⟩, by rw [mul_one]; exact X.isArtinSituation.through, fun x h _ => (hub x h).2.elim fun y h => ⟨inr y, h⟩⟩
  · exact ⟨le_rfl, Ctx.isFin_one fL.reached.le_K, by rw [mul_one]; exact X.nice.reg, fun x h => ⟨(hub x h).1.trans le, fun _ _ _ => rfl⟩, X.lines.distinct,
      Sum.forall.2 ⟨fun a => .inl (self_primes a), fun y => .inr (self_primes y)⟩, by rw [mul_one]; exact X.nice.through, fun x h _ => (mem_primes.1 h).elim fun y h => ⟨inr y, h⟩⟩
  · exact Finset.forall_mem_image.2 fun a _ => up_primes Q a
  · exact Finset.forall_mem_image.2 fun a _ => self_primes a
  · exact (G3 e).1
  · exact (g3 e).1

theorem step_up (Q : Gal D L L' Δ) (am : C.Ample L) (am' : C.Ample L') (hv : Lines D L v c) (sp : ∀ i, (v i).Split D.K L')
    (en : enough (rk D L') ≤ Fintype.card {i // c i = i}) :
    ∃ χ₀, C.Nice L χ₀ v ∧ ∀ χ, C.IsTwist L χ → C.Dominates L (primesOf L (Set.range v)) χ χ₀ →
      ∃ (G : Pair (ι × Δ) C.Ω) (g : Pair ι C.Ω), General (rk D L') G ∧ (diff g).rank ≤ rk D L ∧
        ∀ e, Above (g e) (G e) ∧ pminor (G e) = C.P L' C.inc χ (Q.up v) e ∧ pminor (g e) = C.P L C.inc χ v e := by
  rw [Q.rk] at en ⊢
  have fL := Q.step.lower
  have le : L' ≤ L := Q.step.galois.le
  obtain ⟨B, _, _, w, cB, j, W, X, rfl, inj, hj, jW, -, -, mn⟩ := exists_main Q am hv sp en
  obtain ⟨ψ, tw, gd, an, dm, s⟩ := X.unfold
  let f : ι × Δ → B × Δ := Prod.map j id
  have hf : Function.Injective f := inj.prodMap Function.injective_id
  obtain ⟨r1, t1, -⟩ := dm.simple (w := w ∘ j) le_rfl X.nice.reg fun i => ⟨self_primes _, X.nice.through (inl _)⟩
  obtain ⟨r2, t2, -⟩ := dm.simple (w := Q.up (w ∘ j)) le X.isArtinSituation.reg fun a => ⟨up_primes Q (f a), X.isArtinSituation.through (inl (f a))⟩
  refine ⟨ψ, ⟨⟨tw, r1, t1⟩, gd, an⟩, fun χ tχ d => ?_⟩
  obtain ⟨r3, t3, -⟩ := d.simple le r2 fun a => ⟨up_primes Q a, t2 a⟩
  have hb : C.IsArtinFormalismSituation L L' X.η χ _ _ _ := ⟨X.isArtinSituation.dual, Q.above hv.distinct sp, tχ.isChar,
    fun x h => (X.isArtinSituation.moves x h).imp_right fun h => d.moves x (dm.moves x h), r3, t3⟩
  have S := X.situation_map_inc
  refine exists_step (hv.invol fL) Q.prime en (g₀ := fun e => (free (fun e => (X.g e).map C.inc) e).submatrix j j)
    (G₀ := fun e => (free (fun e => (X.M e).map C.inc) e).submatrix f f)
    (fun e => ⟨fun q q' => (S.above e).inv (j q) (j q'), fun q q' => (S.above e).push (j q) (j q')⟩)
    (fun e q q' n n' => X.varies e (j q) (j q') (inj.ne n) (hj q ▸ inj.ne n'))
    ⟨fun e a b => by simpa [hj] using S.pair.skew e (j a) (j b), le_trans (rank_submatrix_le (diff (free fun e => (X.g e).map C.inc)) j j) S.pair.rank⟩
    (fun α β _ _ _ _ a b k h => X.indepΩ α β (j ∘ a) (j ∘ b) (j ∘ k) ⟨h.card, inj.comp h.ia, inj.comp h.ib, inj.comp h.inj, fun x y => by simpa [hj] using inj.ne (h.ne x y)⟩)
    (mn.rank f f (fun _ => jW _) fun _ => jW _) (fun H hH => ?_) (fun F hF => ?_)
    (fun e k => funext fun J => congrArg C.inc (congrFun (hb.invariant (Q.γ k).2 (fun a => by have := Q.smul_up (w := w ∘ j) (Q.γ k) a; rwa [Q.sec] at this) e) J)) X.s₀
    fun e => ⟨fun s => C.P L C.inc (χ * X.η s) (w ∘ j) e, by simp [X.triv], fun s => by simp [Ctx.P, ((hb.dual.reg_iff hb.isChar hb.moves).1 r3 s).A_empty], fun t => ?_⟩
  · obtain ⟨H, hH', rfl⟩ := extend_pair (hv.invol fL) X.cover.invB inj hj hH
    have s1 := (d.dom (Bool × Finset (ι × Δ) ⊕ Bool × Finset ι) (Sum.elim (fun _ => L') fun _ => L) (fun _ => 1) (Sum.elim (·.1) (·.1))
      (Sum.elim (fun x => Q.up (w ∘ j) '' x.2) fun x => (w ∘ j) '' x.2) (by
        simp only [mul_one]
        rintro (x | x)
        · exact ⟨le, Ctx.isFin_one Q.step.upper.reached.le_K, r2, x.2.finite_toSet.image _, Set.forall_mem_image.2 fun a _ => ⟨up_primes Q a, t2 a⟩⟩
        · exact ⟨le_rfl, Ctx.isFin_one fL.reached.le_K, r1, x.2.finite_toSet.image _, Set.forall_mem_image.2 fun a _ => ⟨self_primes a, t1 a⟩⟩)).spec C.inc
    simp only [mul_one] at s1
    have s2 := (s H hH').comp (Sum.map (Prod.map id (Finset.image f)) (Prod.map id (Finset.image j)))
    refine Spec.trans ((congrArg₂ Spec (funext ?_) (funext ?_)).mp s1) ((congrArg (Spec _) (funext ?_)).mp s2) <;> rintro (⟨e, J⟩ | ⟨e, J⟩)
    exacts [rfl, rfl, congrFun (Ctx.P_comp (w := Q.up w) C.inc f e) J, congrFun (Ctx.P_comp (w := w) C.inc j e) J,
      congrFun (part_pminor_eq_pminor_submatrix hf _) J, congrFun (part_pminor_eq_pminor_submatrix inj _) J]
  · have l := X.lw'.comp hf (c' := fun a => (c a.1, (X.c (f a)).2)) fun a => Prod.ext ((X.cover.comm (f a)).trans (hj _)).symm rfl
    exact Spec.of_hom (.id _) C.inc (by simp) _ F (am'.inC Q.lay' l (fun a => Q.split_smul (sp a.1) (Q.γ _).2) ⟨tχ.mono le, r3, t3⟩ F (Q.rk ▸ hF))
  · obtain ⟨-, t4, -⟩ := d.simple le_rfl r1 fun a => ⟨self_primes a, t1 a⟩
    refine (hb.artin C.inc e t).trans (Finset.prod_congr rfl fun s _ => congrArg _ (funext fun q => ?_))
    rw [Ctx.down, if_pos (((t4 q).mul_iff fL.reached.le_K (hb.dual.isFin s).1).2 fun g h1 h2 => hb.dual.triv s g (Q.free (sp q) ⟨h1, h2⟩)),
      deg, Subgroup.relIndex_eq_one.2 (Q.free (sp q)), Nat.cast_one, one_mul]

end ArtinSoluble.G.LayerInduction
