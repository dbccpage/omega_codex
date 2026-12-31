import Gln.ArtinConjecture.AllFields.Lifts.PrincipalSeries.Defs
import Gln.ArtinConjecture.AllFields.Assembly.StageAnnihilator.Specialisation
noncomputable section
open scoped Classical
namespace ArtinAllFields.GaloisLifts.Fn.IwahoriGrading
open CategoryTheory Function ArtinAllFields.Top Top.ChartAux
variable {Λ G B V Δ E W : Type} [CommRing Λ] [Group G] [CommRing B] [Algebra Λ B] [AddCommGroup V] [Module Λ V] [Module B V] [IsScalarTower Λ B V]
  [CommGroup Δ] [Fintype Δ] [CommGroup E] [Group W] [Fintype W] {I : Ideal Λ} {D : Λ} {n N : ℕ} {M P Q Q' : Rep.{0} Λ G}

theorem factor (π : P ⟶ Q) (su : Surjective π.hom) (f : P.V →ₗ[Λ] Q'.V) (h : ∀ x, π.hom x = 0 → f x = 0) : ∃ l : Q.V →ₗ[Λ] Q'.V, ∀ x, l (π.hom x) = f x := by
  have e (x) : f (surjInv su (π.hom x)) = f x := by rw [← sub_eq_zero, ← map_sub]; exact h _ (by rw [map_sub, surjInv_eq su, sub_self])
  exact ⟨⟨⟨fun y => f (surjInv su y), su.forall₂.2 fun _ _ => by rw [← map_add, e, e, e, map_add]⟩,
    fun c => su.forall.2 fun x => by dsimp only; rw [← map_smul, e, e, map_smul]; rfl⟩, e⟩

theorem factorRep (π : P ⟶ Q) (su : Surjective π.hom) (f : P ⟶ Q') (h : ∀ x, π.hom x = 0 → f.hom x = 0) : ∃ l : Q ⟶ Q', ∀ x, l.hom (π.hom x) = f.hom x := by
  obtain ⟨l, e : ∀ x, _ = f.hom x⟩ := factor π su f.hom.toLinearMap h
  exact ⟨Rep.ofHom ⟨l, fun g => LinearMap.ext (su.forall.2 fun x => by
    show l (Q.ρ g _) = Q'.ρ g (l _)
    rw [← Rep.hom_comm_apply, e, e, Rep.hom_comm_apply])⟩, e⟩

variable (M n) in
def Thru (φ : P ⟶ P) : Prop := ∃ (f : Fin n → (P ⟶ M)) (g : Fin n → (M ⟶ P)), ∀ x, ∑ l, (g l).hom ((f l).hom x) = φ.hom x

theorem built_koszul {φ : P ⟶ P} (k : Thru n M φ) (b : Fin N → (P ⟶ P)) (r : Fin N → P.V →ₗ[Λ] P.V) (bb : ∀ i j x, (b i).hom ((b j).hom x) = (b j).hom ((b i).hom x))
    (inv : ∀ i x, r i ((b i).hom x) = x) (rb : ∀ i j, j ≠ i → ∀ x, r i ((b j).hom x) = (b j).hom (r i x)) (s : Finset (Fin N)) (π : P ⟶ Q) (su : Surjective π.hom)
    (ker : ∀ x, π.hom x = 0 ↔ ∃ y : Fin N → P.V, ∑ i ∈ s, (b i).hom (y i) = x) (φb : ∀ j x, φ.hom ((b j).hom x) = (b j).hom (φ.hom x))
    (ψ : Q ⟶ Q) (hψ : ∀ x, ψ.hom (π.hom x) = π.hom (φ.hom x)) : Tower M (n + s.card) Q ψ := by
  induction s using Finset.cons_induction generalizing Q with
  | empty =>
    obtain ⟨l, e : ∀ x, _ = x⟩ := factorRep π su (𝟙 P) fun x h => ((ker x).1 h).elim fun _ e => e.symm
    obtain ⟨f, g, k⟩ := k
    refine .thru (m := n) (fun i => l ≫ f i) (fun i => g i ≫ π) (su.forall.2 fun x => ?_)
    conv_rhs => rw [hψ, ← e x, ← k, map_sum]
    rfl
  | cons i s ni ih =>
    obtain ⟨Q', q, sq, kq⟩ : ∃ (Q' : Rep.{0} Λ G) (q : P ⟶ Q'), Surjective q.hom ∧ ∀ x, q.hom x = 0 ↔ ∃ y : Fin N → P.V, ∑ i ∈ s, (b i).hom (y i) = x := by
      obtain ⟨K, h⟩ : ∃ K : Submodule Λ P.V, ∀ x, x ∈ K ↔ ∃ y : Fin N → P.V, ∑ i ∈ s, (b i).hom (y i) = x :=
        ⟨LinearMap.range (∑ i ∈ s, (b i).hom.toLinearMap ∘ₗ LinearMap.proj (φ := fun _ => P.V) i), fun x => by simp⟩
      refine ⟨.of (P.ρ.quotient K fun g x m => ?_), Rep.ofHom ⟨K.mkQ, fun _ => rfl⟩, K.mkQ_surjective, fun x => (Submodule.Quotient.mk_eq_zero K).trans (h x)⟩
      obtain ⟨y, rfl⟩ := (h x).1 m
      exact (h _).2 ⟨fun i => P.ρ g (y i), by simp only [map_sum, Rep.hom_comm_apply]⟩
    have st (f : P.V →ₗ[Λ] P.V) (c : ∀ j, j ≠ i → ∀ x, f ((b j).hom x) = (b j).hom (f x)) (x) (h : q.hom x = 0) : q.hom (f x) = 0 := by
      obtain ⟨y, rfl⟩ := (kq x).1 h
      exact (kq _).2 ⟨fun j => f (y j), by rw [map_sum]; exact Finset.sum_congr rfl fun j m => (c j (ne_of_mem_of_not_mem m ni) _).symm⟩
    have z (j) (m : j ∈ s.cons i ni) (x) : π.hom ((b j).hom x) = 0 := (ker _).2 ⟨Pi.single j x, by rw [Finset.sum_eq_single_of_mem j m] <;> simp +contextual⟩
    obtain ⟨f, hf : ∀ x, _ = q.hom ((b i).hom x)⟩ := factorRep q sq (b i ≫ q) (st (b i).hom.toLinearMap fun j _ => bb i j)
    obtain ⟨t, ht : ∀ x, _ = q.hom (r i x)⟩ := factor q sq (q.hom.toLinearMap ∘ₗ r i) (st _ (rb i))
    obtain ⟨g, hg⟩ := factorRep q sq π fun x h => by
      obtain ⟨y, rfl⟩ := (kq x).1 h
      rw [map_sum]; exact Finset.sum_eq_zero fun j m => z j (by simp [m]) _
    obtain ⟨σ, hσ : ∀ x, _ = q.hom x - f.hom (t (q.hom x))⟩ := factor π su (q.hom.toLinearMap - f.hom.toLinearMap ∘ₗ t ∘ₗ q.hom.toLinearMap) fun x h => by
      show q.hom x - f.hom (t (q.hom x)) = 0
      obtain ⟨y, rfl⟩ := (ker x).1 h
      rw [Finset.sum_cons, map_add, (kq _).2 ⟨y, rfl⟩, add_zero, ht, inv, hf, sub_self]
    obtain ⟨χ, hχ : ∀ x, _ = q.hom (φ.hom x)⟩ := factorRep q sq (φ ≫ q) (st φ.hom.toLinearMap fun j _ => φb j)
    rw [Finset.card_cons]
    exact (ih q sq kq χ hχ).coker f g t σ (sq.forall.2 fun x => by rw [hf, ht, inv])
      (su.forall.2 fun x => by rw [hσ, map_sub, ht, hf, hg, hg, z i (by simp), sub_zero]) (sq.forall.2 fun x => by rw [hg, hσ, add_sub_cancel])
      (Rep.hom_ext (DFunLike.ext _ _ (sq.forall.2 fun x => show χ.hom (f.hom (q.hom x)) = f.hom (χ.hom (q.hom x)) by rw [hf, hχ, hχ, hf, φb])))
      (Rep.hom_ext (DFunLike.ext _ _ (sq.forall.2 fun x => show ψ.hom (g.hom (q.hom x)) = g.hom (χ.hom (q.hom x)) by rw [hg, hψ, hχ, hg])))

variable {ρ : Representation B G V} {δ e : Δ →* B}

theorem exists_inverse {τ : E →* B} {gr : V →ₗ[Λ] E →₀ V} (hg : StageAnnihilator.Graded τ gr) (ν : E → ℤ) (u : E) (c : Λˣ) (h : ∀ x, ν (u * x) = ν x + 1) :
    ∃ r : V →ₗ[Λ] V, (∀ v, r ((c.1 • τ u - 1) • v) = v) ∧ ∀ u, (∀ x, ν (u * x) = ν x) → ∀ v, r (τ u • v) = τ u • r v := by
  obtain ⟨w, hw : _ = c.1 • τ u⟩ := ((Group.isUnit u).map τ).smul c
  obtain ⟨k, hk⟩ : ∃ k : ℤ → B, ∀ n, k (n + 1) * w - k n = 1 := by
    obtain ⟨g, e⟩ := HomotopyCayleyHamilton.exists_antideriv fun n : ℤ => (w ^ n).1
    exact ⟨fun n => g n * (w ^ (-n)).1, fun n => by dsimp only; rw [mul_assoc, ← Units.val_mul, ← zpow_add_one, e]; simp [add_mul]⟩
  obtain ⟨r, r1, r2⟩ := hg.integral (P := V) fun x => k (ν x) • LinearMap.id
  refine ⟨r, fun v => ?_, fun u h v => by rw [r2, r1, Finset.smul_sum]; simp [h, smul_smul, mul_comm]⟩
  rw [sub_smul, one_smul, smul_assoc, map_sub, map_smul, r2, r1, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun x _ => ?_).trans (hg.sum v)
  simpa [h, hw, sub_smul, mul_smul] using congrArg (· • gr v x) (hk (ν x))

theorem built_special {φ : B} (k : Thru n M (eqEnd Λ ρ δ e φ)) {τ : E →* B} {gr : V →ₗ[Λ] E →₀ V} (hg : StageAnnihilator.Graded τ gr) (hI : IsNilpotent I)
    (he : ∀ x, e x - 1 ∈ I.map (algebraMap Λ B)) (d : Δ →* E) (hδ : τ.comp d = δ) (pr : E → Δ) (u : Fin N → E) (ν : Fin N → E → ℤ) (c : Fin N → Λˣ)
    (p1 : ∀ x y, pr (d x * y) = x * pr y) (p2 : ∀ i y, pr (u i * y) = pr y) (n1 : ∀ i y, ν i (u i * y) = ν i y + 1) (n2 : ∀ i j, j ≠ i → ∀ y, ν i (u j * y) = ν i y)
    (a : V →ₗ[Λ] Q.V) (su : Surjective a) (aρ : ∀ g v, a (ρ g v) = Q.ρ g (a v)) (𝔞 : Ideal B) (ker : ∀ v, a v = 0 ↔ v ∈ 𝔞 • (⊤ : Submodule B V))
    (gen : ∀ 𝔟, 𝔞 ≤ 𝔟 ↔ (∀ i, (c i).1 • τ (u i) - 1 ∈ 𝔟) ∧ ∀ x, δ x - e x ∈ 𝔟) (hD : φ - algebraMap Λ B D ∈ 𝔞) : Step D (n + N) M Q := by
  obtain ⟨b, hb⟩ : ∃ b : Fin N → B, ∀ i, (c i).1 • τ (u i) - 1 = b i := ⟨_, fun _ => rfl⟩
  have cm {f : V →ₗ[Λ] V} {i} (h : ∀ v, f (τ (u i) • v) = τ (u i) • f v) (v) : f (b i • v) = b i • f v := by simp [← hb, sub_smul, h]
  choose r r1 r2 using fun i => exists_inverse hg (ν i) (u i) (c i) (n1 i)
  simp only [hb] at r1 gen
  obtain ⟨s, hs, sb⟩ : ∃ s : V →ₗ[Λ] V, (∀ v, ∑ x, tw δ e x • s (tw δ e x⁻¹ • v) = v) ∧ ∀ i v, s (b i • v) = b i • s v := by
    obtain ⟨ψ, h1, h2⟩ := hg.exists_norm d pr p1
    let R : Subalgebra Λ B := {
      carrier := {b | ∀ v, ψ (b • v) = b • ψ v}
      mul_mem' := by simp +contextual [mul_smul]
      add_mem' := by simp +contextual [add_smul]
      algebraMap_mem' := by simp }
    have hig : Higman R V δ := ⟨⟨ψ.toAddHom, fun b => b.2⟩, hδ ▸ h1⟩
    obtain ⟨s, hs⟩ := hig.twist (e := e) (I := I.map (algebraMap Λ R)) (hI.map (Ideal.mapHom (algebraMap Λ R))) (by rwa [Ideal.map_map, ← IsScalarTower.algebraMap_eq])
    exact ⟨s.restrictScalars Λ, hs, fun i => s.map_smul ⟨b i, cm (h2 _ (p2 i))⟩⟩
  obtain ⟨m, hm⟩ : ∃ m : V →ₗ[B] eqOn V δ e, ∀ v, (m v).1 = ∑ x, tw δ e x • v := ⟨⟨⟨fun v => ⟨_, mem_tw.2 (smul_norm _ v)⟩,
    fun _ _ => by ext; simp [Finset.sum_add_distrib]⟩, fun c _ => by ext; simp [Finset.smul_sum, smul_comm c]⟩, fun _ => rfl⟩
  have ms (p : eqOn V δ e) : m (s p) = p := Subtype.ext (by simpa only [mem_tw.1 p.2, hm] using hs p)
  have sm : Surjective m := fun p => ⟨_, ms p⟩
  have z {x} (h : x ∈ 𝔞) (v) : a (x • v) = 0 := (ker _).2 (Submodule.smul_mem_smul h trivial)
  have ha (v) : a (s (m v)) = a v := by
    have this (x v) : a (tw δ e x • v) = a v := by
      have := z (((gen _).1 le_rfl).2 x) (e x⁻¹ • v)
      rwa [smul_smul, sub_mul, ← map_mul, mul_inv_cancel, map_one, sub_smul, one_smul, map_sub, sub_eq_zero] at this
    conv_rhs => rw [← hs v]
    rw [hm, ← Equiv.sum_comp (Equiv.inv Δ)]
    simp only [map_sum, this, Equiv.inv_apply]
  let t := s ∘ₗ (eqOn V δ e).subtype.restrictScalars Λ
  have last (v) : D • a (s (m v)) = a (s (φ • m v).1) := by
    have := z hD v
    rw [sub_smul, map_sub, sub_eq_zero, algebraMap_smul] at this
    rw [← m.map_smul, ha, ha, this, map_smul]
  suffices Tower M (n + (Finset.univ : Finset (Fin N)).card) Q (D • 𝟙 Q) from ⟨D • 𝟙 Q, by simpa, fun _ => rfl⟩
  refine built_koszul k (fun i => eqEnd Λ ρ δ e (b i)) (fun i => m.restrictScalars Λ ∘ₗ r i ∘ₗ t) (fun i j (x : eqOn V δ e) => smul_comm (b i) (b j) x)
    (fun i (x : eqOn V δ e) => ?_) (fun i j ne (x : eqOn V δ e) => ?_) .univ (Rep.ofHom (σ := Q.ρ) ⟨a ∘ₗ t, fun g => LinearMap.ext (sm.forall.2 fun v => ?_)⟩)
    (su.forall.2 fun v => ⟨m v, ha v⟩) (fun x : eqOn V δ e => ?_) (fun j (x : eqOn V δ e) => smul_comm φ (b j) x) _ (sm.forall.2 last)
  · show m (r i (s (b i • x.1))) = x
    rw [sb, r1, ms]
  · show m (r i (s (b j • x.1))) = b j • m (r i (s x.1))
    rw [sb, cm (r2 i _ (n2 i j ne)), map_smul]
  · show a (s (ρ g (m v))) = Q.ρ g (a (s (m v)))
    rw [ha, ← aρ, ← ha (ρ g v)]; simp only [hm, map_sum, map_smul]
  show a (s x) = 0 ↔ ∃ y : Fin N → eqOn V δ e, ∑ i, b i • y i = x
  refine ⟨fun h => ?_, by rintro ⟨y, rfl⟩; simp [sb, fun i => z (((gen _).1 le_rfl).1 i)]⟩
  obtain ⟨K, hK⟩ : ∃ K : Submodule B (eqOn V δ e), ∀ x, x ∈ K ↔ ∃ y : Fin N → eqOn V δ e, ∑ i, b i • y i = x :=
    ⟨LinearMap.range (∑ i, b i • LinearMap.proj (R := B) (φ := fun _ => eqOn V δ e) i), fun x => by simp⟩
  have : 𝔞 ≤ K.colon .univ := (gen _).2 ⟨fun i => Submodule.mem_colon.2 fun x _ => (hK _).2 ⟨Pi.single i x, by simp [Pi.single_apply]⟩,
    fun y => Submodule.mem_colon.2 fun x _ => Set.mem_of_eq_of_mem (Subtype.ext (by simp [sub_smul, mem_eqOn.1 x.2])) K.zero_mem⟩
  rw [← hK, ← ms x]
  exact (Submodule.smul_le (P := K.comap m)).2 (fun c h v _ => by simpa using Submodule.mem_colon.1 (this h) (m v) trivial) ((ker _).1 h)

theorem built_chart [Module.Projective Λ P.V] (σ : Symm W ρ δ P) (hn : IsNilpotent I) (he : ∀ x, e x - 1 ∈ I.map (algebraMap Λ B))
    (stable : ∀ w x, ∃ y, σ.actB w (δ x) = δ y ∧ σ.actB w (e x) = e y) {a b : Fin n → B} {c : B}
    (disc : ∀ w, ∑ l, a l * σ.actB w (b l) = if w = 1 then c else 0) :
    ∃ M, Near I M P ∧ ∃ (f : Fin n → (Rep.of (eqRep Λ ρ δ e) ⟶ M)) (g : Fin n → (M ⟶ Rep.of (eqRep Λ ρ δ e))),
      ∀ x, ∑ l, (g l).hom ((f l).hom x) = (eqEnd Λ ρ δ e c).hom x := by
  have cl := close σ.free hn he
  have st := fun w s => act_mem σ stable w (s := s)
  refine ⟨.of (chartRep e σ), ?_, ?_⟩
  · obtain ⟨r, hr⟩ := σ.up_split
    have key (p : V) (q : eqOn V δ (1 : Δ → B)) (h : p - q ∈ I • (⊤ : Submodule Λ V)) : r (nm σ p) - σ.down.hom q ∈ I • (⊤ : Submodule Λ P.V) := by
      rw [← hr (σ.down.hom q), σ.up_down, ← norm_eq_sum_act]; exact map_sub_mem r (map_sub_mem _ h)
    let α := r ∘ₗ (chart e σ).subtype
    have su : Surjective α := LinearMap.range_eq_top.1 <| nakayama hn _ fun y => by
      obtain ⟨q, rfl⟩ := σ.down_surjective y
      obtain ⟨p, hp⟩ := cl.bwd q
      exact ⟨_, ⟨toChart e σ p, rfl⟩, sub_mem_comm_iff.1 (key p q hp)⟩
    have ker (x) (hx : α x = 0) := chart_pure σ cl st le_rfl x <| by
      obtain ⟨p, rfl⟩ := toChart_surjective σ x
      obtain ⟨q, hq⟩ := cl.fwd p
      have := map_sub_mem σ.up (key p q hq)
      rw [show r (nm σ p) = 0 from hx, σ.up_down, ← norm_eq_sum_act, map_zero, zero_sub, neg_mem_iff] at this
      exact (Submodule.sub_mem_iff_left _ this).1 (map_sub_mem (nm σ) hq)
    obtain ⟨β, hβ⟩ := HomotopyCayleyHamilton.exists_lift .id α su
    have := (Module.End.isUnit_iff _).1 (isUnit_of_sub hn (β ∘ₗ α) fun x => ker _ (by rw [map_sub, sub_eq_zero]; exact hβ _))
    refine ⟨.ofBijective α ⟨.of_comp (f := β) this.1, su⟩, fun g => (toChart_surjective σ).forall.2 fun p => ?_⟩
    obtain ⟨q, hq⟩ := cl.fwd p
    have := sub_mem (key (ρ g p) (eqRep Λ ρ δ 1 g q) (map_sub_mem ((ρ g).restrictScalars Λ) hq)) (map_sub_mem (P.ρ g) (key p q hq))
    rwa [show σ.down.hom (eqRep Λ ρ δ 1 g q) = _ from Rep.hom_comm_apply σ.down g q, sub_sub_sub_cancel_right, norm_equivariant] at this
  let m : Rep.of (eqRep Λ ρ δ e) ⟶ Rep.of (chartRep e σ) := Rep.ofHom ⟨toChart e σ, fun γ => LinearMap.ext fun p => Subtype.ext (norm_equivariant σ γ p)⟩
  have sub : ∀ x ∈ chart e σ, x ∈ eqOn V δ e := by rintro _ ⟨p, hp, rfl⟩; rw [norm_eq_sum_act]; exact sum_mem fun w _ => st w p hp
  let i : Rep.of (chartRep e σ) ⟶ Rep.of (eqRep Λ ρ δ e) := Rep.ofHom ⟨⟨⟨fun x => ⟨x, sub x x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  refine ⟨fun l => eqEnd Λ ρ δ e (b l) ≫ m, fun l => i ≫ eqEnd Λ ρ δ e (a l), fun x : eqOn V δ e => Subtype.ext ((Submodule.coe_sum _ _ _).trans ?_)⟩
  show ∑ l, a l • nm σ (b l • x.1) = c • x.1
  simp only [norm_eq_sum_act, σ.act_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, disc]

end ArtinAllFields.GaloisLifts.Fn.IwahoriGrading
